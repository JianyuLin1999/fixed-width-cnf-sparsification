import TunedGrid
import TunedTail
import Bridge

/-!
# Assembling independent two-scale blocks
-/
namespace Flagship.Tuned
open Finset Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Template
variable {Ω W : Type*} {T : Finset Ω} {V : Finset W}

open Challenge

variable {P A U D : Type*}

abbrev Layout (k d : ℕ) (P : Type*) := Fin (slots d) × P ↪ Fin (height k d)

/-- Lift a single-block placement to the product of independent blocks. -/
def placement (E : Ω → Layout k d P) (u : Fin m → Ω) :
    Index d m × P ↪ Fin (size k d m) where
  toFun x := finProdFinEquiv (x.1.1, E (u x.1.1) (x.1.2, x.2))
  inj' := by
    rintro ⟨⟨i,j⟩,p⟩ ⟨⟨i',j'⟩,p'⟩ h
    have h' : (i, E (u i) (j,p)) = (i', E (u i') (j',p')) := finProdFinEquiv.injective h
    have hi := congrArg Prod.fst h'
    change i = i' at hi
    subst i'
    have hpair := (E (u i)).injective (congrArg Prod.snd h')
    cases hpair
    rfl

theorem zeros_placement (E : Ω → Layout k d P) (u : Fin m → Ω)
    (Z : A → Set P) (w : Index d m → A) (i : Fin m) (v : Fin (height k d)) :
    finProdFinEquiv (i, v) ∈ zeros (placement E u) Z w ↔
      v ∈ zeros (E (u i)) Z (fun j => w (i, j)) := by
  constructor
  · rintro ⟨⟨b,j⟩,p,hp,he⟩
    have h : (b, E (u b) (j,p)) = (i, v) := finProdFinEquiv.injective he
    have hb : b = i := congrArg Prod.fst h
    subst b
    exact ⟨j,p,hp,congrArg Prod.snd h⟩
  · rintro ⟨j,p,hp,rfl⟩
    exact ⟨(i,j),p,hp,rfl⟩

theorem legal_copies {H : CNF (height k d)} (E : Ω → Layout k d P) (Z : A → Set P)
    (legal : ∀ o ∈ T, ∀ w, truth (zeros (E o) Z w) ∈ sol H)
    (u : Fin m → Ω) (hu : u ∈ iid m T) (w : Index d m → A) :
    truth (zeros (placement E u) Z w) ∈ sol (copies k d m H) := by
  rw [sol_copies]
  intro i
  have eq : (fun v => truth (zeros (placement E u) Z w) (finProdFinEquiv (i, v))) =
      truth (zeros (E (u i)) Z (fun j => w (i, j))) := by
    funext v
    unfold truth
    have h := zeros_placement E u Z w i v
    split
    · rw [if_pos (h.mp (by assumption))]
    · rw [if_neg (h.not.mp (by assumption))]
  rw [eq]
  exact legal _ (Fintype.mem_piFinset.mp hu i) _

theorem lift_positive (E : Ω → Layout k d P) (u : Fin m → Ω) (i : Fin m)
    (j : Fin (slots d)) (Y : Finset P) :
    positives (slot (placement E u) (i,j)) Y =
      (positives (slot (E (u i)) j) Y).map (liftLit k d i) := by
  ext l
  rw [mem_positive, mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_, (mem_positive _ _ _).mpr ⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (mem_positive _ _ _).mp hr
    exact ⟨p,hp,rfl⟩

variable [Fintype U]

theorem illegal_copies {H : CNF (height k d)} (E : Ω → Layout k d P) (draw : U → Finset P)
    (illegal : ∀ o ∈ T, ∀ j, Illegal (E o) draw H j)
    (u : Fin m → Ω) (hu : u ∈ iid m T) (i : Index d m) :
    Illegal (placement E u) draw (copies k d m H) i := by
  obtain ⟨i,j⟩ := i
  apply (illegal (u i) (Fintype.mem_piFinset.mp hu i) j).trans
  apply sum_le_sum
  intro x _
  rw [lift_positive]
  by_cases hx : positives (slot (E (u i)) j) (draw x) ∈ H
  · have hmem : (positives (slot (E (u i)) j) (draw x)).map (liftLit k d i) ∈ copies k d m H :=
      mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩
    simp [ind, hx, hmem]
  · rw [show ind (positives (slot (E (u i)) j) (draw x) ∈ H) = 0 by simp [ind, hx]]
    exact nonneg _

def freeAt (E : Ω → Layout k d P) (draw : U → Finset P) (G : CNF (size k d m))
    (i : Fin m) (o : Ω) : Finset (Fin (slots d)) :=
  univ.filter fun j =>
    (∑ x, ind ((positives (slot (E o) j) (draw x)).map (liftLit k d i) ∈ G)) ≤
      Fintype.card U / (4 : ℝ)

theorem free_copies (E : Ω → Layout k d P) (draw : U → Finset P) (G : CNF (size k d m))
    (u : Fin m → Ω) (i : Fin m) (j : Fin (slots d)) :
    j ∈ freeAt E draw G i (u i) ↔ Free (placement E u) draw G (i,j) := by
  simp only [freeAt, mem_filter, mem_univ, true_and, Free, lift_positive]

variable [DecidableEq A] [DecidableEq P] [Fintype A] [Fintype P] [Fintype D]
  [Nonempty A] [Nonempty U] [Nonempty D]

omit [Nonempty A] [Fintype P] [DecidableEq A] [DecidableEq P] in
theorem frac_sat (E : Index d m × P ↪ Fin (size k d m)) (Z : A → Set P)
    (G : CNF (size k d m)) :
    frac univ (fun w => truth (zeros E Z w) ∈ sol G) =
      Restore.density (Words E Z G) := by
  have h : ∀ w, w ∈ Words E Z G ↔
      w ∈ (univ : Finset (Index d m → A)) ∧ truth (zeros E Z w) ∈ sol G := by
    intro w
    exact mem_filter
  rw [frac_of_set _ _ _ h, Restore.density, card_univ, Fintype.card_fun, Nat.cast_pow]

/-- This version discharges the good-template estimate by the slot theorem.
The geometric hypotheses and the specified-slot tail are local to one block. -/
theorem onePiece_of_geometry (a : Valid k d) (hm : 512000 ≤ (m:ℝ)*capacity k d) (ht : T.Nonempty)
    {H : CNF (height k d)} (E : Ω → Layout k d P) (Z : A → Set P)
    (draw : U → Finset P) (sample : A → D → Finset P)
    (geom : GridLaw k d Z draw sample)
    (legal : ∀ o ∈ T, ∀ w, truth (zeros (E o) Z w) ∈ sol H)
    (illegal : ∀ o ∈ T, ∀ j, Illegal (E o) draw H j)
    (each : ∀ G : CNF (size k d m), ∀ i ∈ light k d m G,
      ∀ S : Finset (Fin (slots d)), S.card = half d →
        frac T (fun u => ∀ j ∈ S, j ∉ freeAt E draw G i u) ≤ specifiedBound k d) :
    ∃ μ : Law (size k d m), OnePiece (1/512000) k d m (copies k d m H) μ := by
  let read := fun u (w : Index d m → A) => truth (zeros (placement E u) Z w)
  have hv : (univ : Finset (Index d m → A)).Nonempty := univ_nonempty
  refine ⟨_, onePiece_of_slots a hm ht hv read
    (fun u hu w _ => legal_copies E Z legal u hu w) ?_⟩
  intro G _ hw hs _
  refine ⟨freeAt E draw G, each G, ?_⟩
  intro u hu hmany
  let g := fun i => freeAt E draw G i (u i)
  have card : Fintype.card (Index d m) = m * slots d := by simp [Index]
  have enough : Fintype.card (Index d m) ≤ 8 * (joined g).card := by
    rw [card, joined_card]; exact hmany
  have hfree : ∀ l ∈ joined g, Free (placement E u) draw G l := by
    rintro ⟨i,j⟩ hl
    exact (free_copies E draw G u i j).mp (mem_filter.mp hl).2
  have ha := word_bound a Z draw sample geom (placement E u) (copies k d m H) G
    hw (fun _ hx => hs hx) (joined g) enough (fun i _ => illegal_copies E draw illegal u hu i) hfree
  rw [card] at ha
  unfold read
  rw [frac_sat]
  exact ha

/-! The specified-slot hypothesis can be stated with no global output,
copy count or global input. Pull back the relevant clauses to one block. -/

def catalog (k d : ℕ) (G : CNF (size k d m)) (i : Fin m) : CNF (height k d) :=
  univ.filter fun c => c.card = k ∧ (∀ l ∈ c, l.2 = true) ∧ c.map (liftLit k d i) ∈ G

theorem catalog_le (G : CNF (size k d m)) (i : Fin m) :
    (catalog k d G i).card ≤ localCharge k d G i := by
  have hsub : (catalog k d G i).image (fun c => c.map (liftLit k d i)) ⊆
      (charged k d m G).filter (inBlock k d i) := by
    intro c₀ hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    obtain ⟨_,hcard,hpos,hm⟩ := mem_filter.mp hc
    have hi : inBlock k d i (c.map (liftLit k d i)) := by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hl
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, p.1))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm, (card_map _).trans hcard, ?_, i, hi⟩, hi⟩
    intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hl
    exact hpos p hp
  have inj : Function.Injective (fun c : Rate.Clause (height k d) => c.map (liftLit k d i)) := by
    intro c c₁ he
    change c.map (liftLit k d i) = c₁.map (liftLit k d i) at he
    ext l
    have hx : liftLit k d i l ∈ c.map (liftLit k d i) ↔ liftLit k d i l ∈ c₁.map (liftLit k d i) := by rw [he]
    simpa using hx
  exact (card_image_of_injective _ inj).ge.trans (card_le_card hsub)

omit [DecidableEq A] [DecidableEq P] [Fintype P] [Nonempty A] [Nonempty U]
  [Fintype A] [Fintype D] [Nonempty D] in
theorem free_local_iff (E : Ω → Layout k d P) (draw : U → Finset P)
    (full : ∀ x, (draw x).card = k) (G : CNF (size k d m)) (i : Fin m)
    (u : Ω) (j : Fin (slots d)) :
    j ∈ freeAt E draw G i u ↔ Free (E u) draw (catalog k d G i) j := by
  have he (x : U) :
      (positives (slot (E u) j) (draw x)).map (liftLit k d i) ∈ G ↔
      positives (slot (E u) j) (draw x) ∈ catalog k d G i := by
    rw [catalog, mem_filter]
    constructor
    · intro hg
      refine ⟨mem_univ _, (size_pos _ _).trans (full x), ?_, hg⟩
      intro l hl
      obtain ⟨p,_,rfl⟩ := (mem_positive _ _ _).mp hl
      rfl
    · exact fun h => h.2.2.2
  simp only [freeAt, mem_filter, mem_univ, true_and, Free, he]

/-- All data in this interface refer to a single block. The final condition
involves an arbitrary small catalog of local clauses, with no global piece. -/
structure Block (k d : ℕ) where
  Seed : Type
  Point : Type
  Letter : Type
  Draw : Type
  Aux : Type
  [decp : DecidableEq Point]
  [deca : DecidableEq Letter]
  [fp : Fintype Point]
  [fa : Fintype Letter]
  [fu : Fintype Draw]
  [fd : Fintype Aux]
  [na : Nonempty Letter]
  [nu : Nonempty Draw]
  [nd : Nonempty Aux]
  T : Finset Seed
  ht : T.Nonempty
  H : CNF (height k d)
  input : positiveInput k H
  E : Seed → Layout k d Point
  Z : Letter → Set Point
  draw : Draw → Finset Point
  sample : Letter → Aux → Finset Point
  geom : GridLaw k d Z draw sample
  legal : ∀ o ∈ T, ∀ w, truth (zeros (E o) Z w) ∈ sol H
  illegal : ∀ o ∈ T, ∀ j, Illegal (E o) draw H j
  specified : ∀ B : CNF (height k d), (B.card : ℝ) ≤ 2 * blockBudget k d →
    ∀ S : Finset (Fin (slots d)), S.card = half d →
      frac T (fun o => ∀ j ∈ S, ¬ Free (E o) draw B j) ≤ specifiedBound k d

theorem Block.onePiece (a : Valid k d) (hm : 512000 ≤ (m:ℝ)*capacity k d) (b : Block k d) :
    ∃ μ : Law (size k d m), OnePiece (1/512000) k d m (copies k d m b.H) μ := by
  let _ := b.decp
  let _ := b.deca
  let _ := b.fp
  let _ := b.fa
  let _ := b.fu
  let _ := b.fd
  let _ := b.na
  let _ := b.nu
  let _ := b.nd
  apply onePiece_of_geometry a hm b.ht b.E b.Z b.draw b.sample b.geom b.legal b.illegal
  intro G i hi S hs
  have hsmall : ((catalog k d G i).card : ℝ) ≤ 2 * blockBudget k d :=
    (Nat.cast_le.mpr (catalog_le G i)).trans (mem_filter.mp hi).2
  have he : (fun o => ∀ j ∈ S, j ∉ freeAt b.E b.draw G i o) =
      (fun o => ∀ j ∈ S, ¬ Free (b.E o) b.draw (catalog k d G i) j) := by
    funext o
    simp only [free_local_iff b.E b.draw b.geom.full]
  rw [he]
  exact b.specified _ hsmall S hs


end
end Flagship.Tuned
