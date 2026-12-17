import Projected
import Typical

/-!
# Projected formulas as a predetermined dictionary of zero sets

The random host records the absent positive clauses. A solution is encoded
by its zero set, independently of the number of witnesses or pieces that
accept it. The prepared dictionary depends only on n, w and p.
-/

namespace Typical.ProjectedDictionary

open Finset Flagship.Projected
open scoped Classical
noncomputable section

variable {n k w p M : ℕ} {δ : ℝ} {A : Type*}

/-- A point of the host model names exactly the false variables. -/
def assignment (x : Point n) : Assignment (Fin n) := fun i => decide (i ∉ x)

def zeros (y : Assignment (Fin n)) : Point n := univ.filter fun i => y i = false

@[simp] theorem assignment_true {x : Point n} {i : Fin n} :
    assignment x i = true ↔ i ∉ x := by simp [assignment]

@[simp] theorem zeros_assignment (x : Point n) : zeros (assignment x) = x := by
  ext i
  simp [zeros,assignment]

@[simp] theorem assignment_zeros (y : Assignment (Fin n)) : assignment (zeros y) = y := by
  funext i
  cases h : y i <;> simp [assignment,zeros,h]

def zeroEquiv (n : ℕ) : Point n ≃ Assignment (Fin n) :=
  ⟨assignment, zeros, zeros_assignment, assignment_zeros⟩

def points (S : Set (Assignment (Fin n))) : Finset (Point n) :=
  univ.filter fun x => assignment x ∈ S

@[simp] theorem mem_points {x : Point n} {S : Set (Assignment (Fin n))} :
    x ∈ points S ↔ assignment x ∈ S := by simp [points]

theorem points_injective (n : ℕ) : Function.Injective (points (n := n)) := by
  intro S T h
  ext y
  have he : zeros y ∈ points S ↔ zeros y ∈ points T := by rw [h]
  simpa using he

/-! ## Identifying the target on the Boolean cube -/

def input (H : Graph n k) : CNF (Fin n) :=
  (univ \ H).image fun e => e.val.image fun i => (i,true)

theorem input_positive (H : Graph n k) (C : Clause (Fin n)) (hc : C ∈ input H) :
    C.card = k ∧ ∀ l ∈ C, l.2 = true := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hc
  constructor
  · rw [card_image_of_injective _ (show Function.Injective
        (fun i : Fin n => (i,true)) from fun _ _ h => congrArg Prod.fst h)]
    exact (mem_powersetCard.mp e.property).2
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    rfl

theorem input_sat (H : Graph n k) (x : Point n) :
    Sat (input H) (assignment x) ↔ x ∈ solutions (edges n k) H := by
  rw [clique_iff]
  constructor
  · intro h e he
    by_contra hne
    have he' : e ∈ univ \ H := mem_sdiff.mpr ⟨mem_univ _,hne⟩
    obtain ⟨l,hl,hs⟩ := h _ (mem_image_of_mem
      (fun f : Edge n k => f.val.image fun i => (i,true)) he')
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    exact assignment_true.mp hs (he hi)
  · intro h C hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    have hn : ¬e.val ⊆ x := fun hs => (mem_sdiff.mp he).2 (h e hs)
    obtain ⟨i,hi,hix⟩ := not_subset.mp hn
    exact ⟨(i,true),mem_image.mpr ⟨i,hi,rfl⟩,assignment_true.mpr hix⟩

theorem input_points (H : Graph n k) :
    points {y | Sat (input H) y} = solutions (edges n k) H := by
  ext x
  rw [mem_points]
  exact input_sat H x

/-! ## A common alphabet even with unrestricted witness bits -/

def piece (F : CNF (Fin n ⊕ A)) : Finset (Point n) := points (Proj F)

@[simp] theorem mem_piece {F : CNF (Fin n ⊕ A)} {x : Point n} :
    x ∈ piece F ↔ ∃ y : Assignment A, Sat F (Sum.elim (assignment x) y) :=
  mem_points

def dict (n w p : ℕ) : Dictionary n :=
  (dictionary (Fin n) (p-1) w p).image points

theorem dict_card (n w p : ℕ) :
    (dict n w p).card ≤ B (B ((n+(p-1))*2) w) p := by
  unfold dict
  rw [card_image_of_injective _ (points_injective n)]
  simpa using dictionary_card (Fin n) (p-1) w p

theorem piece_mem (F : CNF (Fin n ⊕ A)) (hw : Width F w) (hp : F.card ≤ p) :
    piece F ∈ dict n w p :=
  mem_image_of_mem points (in_dictionary_pruned F hw hp)

/-- Precisely the subsets of the point space realizable with the canonical
witness alphabet. This also includes the budget p = 0. -/
theorem mem_dict_iff {U : Finset (Point n)} :
    U ∈ dict n w p ↔ ∃ F : CNF (Fin n ⊕ Fin (p-1)),
      Width F w ∧ F.card ≤ p ∧ piece F = U := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨F,hf,rfl⟩ := mem_image.mp hs
    obtain ⟨hc,hp⟩ := mem_small.mp hf
    exact ⟨F,fun C hC => (mem_small.mp (hc hC)).2,hp,rfl⟩
  · rintro ⟨F,hw,hp,rfl⟩
    exact piece_mem F hw hp

/-! ## Indexing by arbitrary piece identifiers, including repeated pieces -/

variable {I : Type*} {aux : I → Type*}

def accepted (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i)) : Finset (Point n) :=
  J.biUnion fun i => piece (F i)

@[simp] theorem mem_accepted {J : Finset I} {F : ∀ i, CNF (Fin n ⊕ aux i)} {x : Point n} :
    x ∈ accepted J F ↔
      ∃ i ∈ J, ∃ y : Assignment (aux i), Sat (F i) (Sum.elim (assignment x) y) := by
  simp [accepted]

theorem represents_of_family (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : J.card ≤ M) (hw : ∀ i ∈ J, Width (F i) w) (hp : ∀ i ∈ J, (F i).card ≤ p)
    {S : Finset (Point n)} (herr : (distance (accepted J F) S : ℝ) ≤ δ * S.card) :
    represents (dict n w p) M δ S := by
  let D := J.image fun i => piece (F i)
  have hd : D ⊆ dict n w p := by
    intro U hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact piece_mem _ (hw i hi) (hp i hi)
  have he : D.biUnion id = accepted J F := by
    ext x
    simp [D,accepted]
  exact ⟨D,hd,card_image_le.trans hM,he.symm ▸ herr⟩

theorem mem_successes (H : Graph n k) (J : Finset I) (F : ∀ i, CNF (Fin n ⊕ aux i))
    (hM : J.card ≤ M) (hw : ∀ i ∈ J, Width (F i) w) (hp : ∀ i ∈ J, (F i).card ≤ p)
    (herr : (distance (accepted J F) (solutions (edges n k) H) : ℝ) ≤
      δ * (solutions (edges n k) H).card) :
    H ∈ successes (edges n k) (dict n w p) M δ :=
  mem_filter.mpr ⟨mem_univ _,represents_of_family J F hM hw hp herr⟩

/-- The dictionary success event is exactly the success event for the
canonical finite collection of projected CNFs. Together with mem_successes,
this also covers arbitrary, piece-dependent witness types. -/
theorem mem_successes_iff {H : Graph n k} :
    H ∈ successes (edges n k) (dict n w p) M δ ↔
      ∃ T : Finset (CNF (Fin n ⊕ Fin (p-1))), T.card ≤ M ∧
        (∀ F ∈ T, Width F w ∧ F.card ≤ p) ∧
        (distance (T.biUnion piece) (solutions (edges n k) H) : ℝ) ≤
          δ * (solutions (edges n k) H).card := by
  constructor
  · intro h
    obtain ⟨D,hd,hm,herr⟩ := (mem_filter.mp h).2
    have hx : ∀ U : ↥D, ∃ F : CNF (Fin n ⊕ Fin (p-1)),
        Width F w ∧ F.card ≤ p ∧ piece F = U.val :=
      fun U => mem_dict_iff.mp (hd U.property)
    choose f hf using hx
    let T := D.attach.image f
    have ht : T.card ≤ M := card_image_le.trans (by simpa using hm)
    have hs : ∀ F ∈ T, Width F w ∧ F.card ≤ p := by
      intro F hF
      obtain ⟨U,_,rfl⟩ := mem_image.mp hF
      exact ⟨(hf U).1,(hf U).2.1⟩
    have he : T.biUnion piece = D.biUnion id := by
      ext x
      constructor
      · intro hx
        obtain ⟨F,hF,hx⟩ := mem_biUnion.mp hx
        obtain ⟨U,_,rfl⟩ := mem_image.mp hF
        rw [(hf U).2.2] at hx
        exact mem_biUnion.mpr ⟨U.val,U.property,hx⟩
      · intro hx
        obtain ⟨U,hU,hx⟩ := mem_biUnion.mp hx
        let u : ↥D := ⟨U,hU⟩
        refine mem_biUnion.mpr ⟨f u,mem_image_of_mem f (mem_attach _ u),?_⟩
        rw [(hf u).2.2]
        exact hx
    exact ⟨T,ht,hs,he.symm ▸ herr⟩
  · rintro ⟨T,hM,hT,herr⟩
    exact mem_successes (aux := fun _ => Fin (p-1)) H T id hM
      (fun F hF => (hT F hF).1) (fun F hF => (hT F hF).2) herr

/-- The finite 04 lower bound with the explicit 05 budget. Only the two
binomial sums remain to be bounded for a given set of numerical parameters. -/
theorem finite_lower {s : Parameters n k} {d ε : ℝ}
    (hk : 0 < k) (hd : 0 ≤ δ) (h : s.Valid M δ d ε)
    (hscale : 8 ≤ ε * (n.choose k : ℝ))
    (hbudget : (B (B ((n+(p-1))*2) w) p : ℝ) ≤ (2 : ℝ)^((d-ε) * n.choose k)) :
    prob (successes (edges n k) (dict n w p) M δ) ≤ prob s.atypical +
      (2 : ℝ)^(-(ε/8 * n.choose k)) :=
  Parameters.finite_lower hk hd h hscale (dict n w p)
    ((Nat.cast_le.mpr (dict_card n w p)).trans hbudget)

end
end Typical.ProjectedDictionary
