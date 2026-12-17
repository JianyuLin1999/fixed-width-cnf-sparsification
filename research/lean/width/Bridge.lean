import Template
import SlotBound

/-!
# Local geometry to a uniform-base contradiction

All sampling hypotheses in the final interface concern a single block.
The reduction constructs the word law and accounts for arbitrary output
clauses signed across blocks.
-/

namespace Flagship.Template
open Finset Rate
open scoped Classical
noncomputable section

variable {Ω : Type*} {T : Finset Ω} {k m : ℕ}

/-! ## Connecting local template geometry to the good-template bound -/

open Challenge

variable {P A U D : Type*}

abbrev Index (k m : ℕ) := Fin m × Fin (slots k)
abbrev Layout (k : ℕ) (P : Type*) := Fin (slots k) × P ↪ Fin (height k)

/-- Lift a single-block placement to the product of independent blocks. -/
def placement (E : Ω → Layout k P) (u : Fin m → Ω) :
    Index k m × P ↪ Fin (size k m) where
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

theorem zeros_placement (E : Ω → Layout k P) (u : Fin m → Ω)
    (Z : A → Set P) (w : Index k m → A) (i : Fin m) (v : Fin (height k)) :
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

theorem legal_copies {H : CNF (height k)} (E : Ω → Layout k P) (Z : A → Set P)
    (legal : ∀ o ∈ T, ∀ w, truth (zeros (E o) Z w) ∈ sol H)
    (u : Fin m → Ω) (hu : u ∈ iid m T) (w : Index k m → A) :
    truth (zeros (placement E u) Z w) ∈ sol (copies k m H) := by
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

theorem mem_positive {X : Type*} (e : P ↪ X) (Y : Finset P) (l : X × Bool) :
    l ∈ positives e Y ↔ ∃ p ∈ Y, (e p, true) = l :=
  mem_image

theorem lift_positive (E : Ω → Layout k P) (u : Fin m → Ω) (i : Fin m)
    (j : Fin (slots k)) (Y : Finset P) :
    positives (slot (placement E u) (i,j)) Y =
      (positives (slot (E (u i)) j) Y).map (liftLit k i) := by
  ext l
  rw [mem_positive, mem_map]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_, (mem_positive _ _ _).mpr ⟨p,hp,rfl⟩,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (mem_positive _ _ _).mp hr
    exact ⟨p,hp,rfl⟩

variable [Fintype U]

theorem illegal_copies {H : CNF (height k)} (E : Ω → Layout k P) (draw : U → Finset P)
    (illegal : ∀ o ∈ T, ∀ j, Illegal (E o) draw H j)
    (u : Fin m → Ω) (hu : u ∈ iid m T) (i : Index k m) :
    Illegal (placement E u) draw (copies k m H) i := by
  obtain ⟨i,j⟩ := i
  apply (illegal (u i) (Fintype.mem_piFinset.mp hu i) j).trans
  apply sum_le_sum
  intro x _
  rw [lift_positive]
  by_cases hx : positives (slot (E (u i)) j) (draw x) ∈ H
  · have hmem : (positives (slot (E (u i)) j) (draw x)).map (liftLit k i) ∈ copies k m H :=
      mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ hx⟩
    simp [ind, hx, hmem]
  · rw [show ind (positives (slot (E (u i)) j) (draw x) ∈ H) = 0 by simp [ind, hx]]
    exact nonneg _

def freeAt (E : Ω → Layout k P) (draw : U → Finset P) (G : CNF (size k m))
    (i : Fin m) (o : Ω) : Finset (Fin (slots k)) :=
  univ.filter fun j =>
    (∑ x, ind ((positives (slot (E o) j) (draw x)).map (liftLit k i) ∈ G)) ≤
      Fintype.card U / (4 : ℝ)

theorem free_copies (E : Ω → Layout k P) (draw : U → Finset P) (G : CNF (size k m))
    (u : Fin m → Ω) (i : Fin m) (j : Fin (slots k)) :
    j ∈ freeAt E draw G i (u i) ↔ Free (placement E u) draw G (i,j) := by
  simp only [freeAt, mem_filter, mem_univ, true_and, Free, lift_positive]

def joined (g : Fin m → Finset (Fin (slots k))) : Finset (Index k m) :=
  univ.filter fun i => i.2 ∈ g i.1

theorem joined_card (g : Fin m → Finset (Fin (slots k))) :
    (joined g).card = ∑ i, (g i).card := by
  rw [joined, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp

variable [DecidableEq A] [DecidableEq P] [Fintype A] [Fintype P] [Fintype D]
  [Nonempty A] [Nonempty U] [Nonempty D]

omit [Nonempty A] [Fintype P] [DecidableEq A] [DecidableEq P] in
theorem frac_sat (E : Index k m × P ↪ Fin (size k m)) (Z : A → Set P)
    (G : CNF (size k m)) :
    frac univ (fun w => truth (zeros E Z w) ∈ sol G) =
      Restore.density (Words E Z G) := by
  have h : ∀ w, w ∈ Words E Z G ↔
      w ∈ (univ : Finset (Index k m → A)) ∧ truth (zeros E Z w) ∈ sol G := by
    intro w
    exact mem_filter
  rw [frac_of_set _ _ _ h, Restore.density, card_univ, Fintype.card_fun, Nat.cast_pow]

/-- This version discharges the good-template estimate by the slot theorem.
The geometric hypotheses and the specified-slot tail are local to one block. -/
theorem onePiece_of_geometry (hk : 2000 ≤ k) (hm : 0 < m) (ht : T.Nonempty)
    {H : CNF (height k)} (E : Ω → Layout k P) (Z : A → Set P)
    (draw : U → Finset P) (sample : A → D → Finset P)
    (geom : Sampler k Z draw sample)
    (legal : ∀ o ∈ T, ∀ w, truth (zeros (E o) Z w) ∈ sol H)
    (illegal : ∀ o ∈ T, ∀ j, Illegal (E o) draw H j)
    (each : ∀ G : CNF (size k m), ∀ i ∈ light k m G,
      ∀ S : Finset (Fin (slots k)), S.card = half k →
        frac T (fun u => ∀ j ∈ S, j ∉ freeAt E draw G i u) ≤ specifiedBound k) :
    ∃ μ : Law (size k m), OnePiece (1/512000) k m (copies k m H) μ := by
  let read := fun u (w : Index k m → A) => truth (zeros (placement E u) Z w)
  have hv : (univ : Finset (Index k m → A)).Nonempty := univ_nonempty
  refine ⟨_, onePiece_of_slots hk hm ht hv read
    (fun u hu w _ => legal_copies E Z legal u hu w) ?_⟩
  intro G _ hw hs _
  refine ⟨freeAt E draw G, each G, ?_⟩
  intro u hu hmany
  let g := fun i => freeAt E draw G i (u i)
  have card : Fintype.card (Index k m) = m * slots k := by simp [Index]
  have enough : Fintype.card (Index k m) ≤ 8 * (joined g).card := by
    rw [card, joined_card]; exact hmany
  have hfree : ∀ l ∈ joined g, Free (placement E u) draw G l := by
    rintro ⟨i,j⟩ hl
    exact (free_copies E draw G u i j).mp (mem_filter.mp hl).2
  have ha := slot_bound hk Z draw sample geom (placement E u) (copies k m H) G
    hw (fun _ hx => hs hx) (joined g) enough (fun i _ => illegal_copies E draw illegal u hu i) hfree
  rw [card] at ha
  unfold read
  rw [frac_sat]
  exact ha

/-! The specified-slot hypothesis can be stated with no global output,
copy count or global input. Pull back the relevant clauses to one block. -/

def catalog (k : ℕ) (G : CNF (size k m)) (i : Fin m) : CNF (height k) :=
  univ.filter fun c => c.card = k ∧ (∀ l ∈ c, l.2 = true) ∧ c.map (liftLit k i) ∈ G

theorem catalog_le (G : CNF (size k m)) (i : Fin m) :
    (catalog k G i).card ≤ localCharge k G i := by
  have hsub : (catalog k G i).image (fun c => c.map (liftLit k i)) ⊆
      (charged k m G).filter (inBlock k i) := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    obtain ⟨_,hcard,hpos,hm⟩ := mem_filter.mp hc
    have hi : inBlock k i (c.map (liftLit k i)) := by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hl
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, p.1))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm, (card_map _).trans hcard, ?_, i, hi⟩, hi⟩
    intro l hl
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hl
    exact hpos p hp
  have inj : Function.Injective (fun c : Rate.Clause (height k) => c.map (liftLit k i)) := by
    intro c d he
    change c.map (liftLit k i) = d.map (liftLit k i) at he
    ext l
    have hx : liftLit k i l ∈ c.map (liftLit k i) ↔ liftLit k i l ∈ d.map (liftLit k i) := by rw [he]
    simpa using hx
  exact (card_image_of_injective _ inj).ge.trans (card_le_card hsub)

omit [DecidableEq A] [DecidableEq P] [Fintype P] [Nonempty A] [Nonempty U]
  [Fintype A] [Fintype D] [Nonempty D] in
theorem free_local_iff (E : Ω → Layout k P) (draw : U → Finset P)
    (full : ∀ x, (draw x).card = k) (G : CNF (size k m)) (i : Fin m)
    (u : Ω) (j : Fin (slots k)) :
    j ∈ freeAt E draw G i u ↔ Free (E u) draw (catalog k G i) j := by
  have he (x : U) :
      (positives (slot (E u) j) (draw x)).map (liftLit k i) ∈ G ↔
      positives (slot (E u) j) (draw x) ∈ catalog k G i := by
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
structure Block (k : ℕ) where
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
  H : CNF (height k)
  input : positiveInput k H
  E : Seed → Layout k Point
  Z : Letter → Set Point
  draw : Draw → Finset Point
  sample : Letter → Aux → Finset Point
  geom : Sampler k Z draw sample
  legal : ∀ o ∈ T, ∀ w, truth (zeros (E o) Z w) ∈ sol H
  illegal : ∀ o ∈ T, ∀ j, Illegal (E o) draw H j
  specified : ∀ B : CNF (height k), (B.card : ℝ) ≤ 2 * blockBudget k →
    ∀ S : Finset (Fin (slots k)), S.card = half k →
      frac T (fun o => ∀ j ∈ S, ¬ Free (E o) draw B j) ≤ specifiedBound k

theorem Block.onePiece (hk : 2000 ≤ k) (hm : 0 < m) (b : Block k) :
    ∃ μ : Law (size k m), OnePiece (1/512000) k m (copies k m b.H) μ := by
  let _ := b.decp
  let _ := b.deca
  let _ := b.fp
  let _ := b.fa
  let _ := b.fu
  let _ := b.fd
  let _ := b.na
  let _ := b.nu
  let _ := b.nd
  apply onePiece_of_geometry hk hm b.ht b.E b.Z b.draw b.sample b.geom b.legal b.illegal
  intro G i hi S hs
  have hsmall : ((catalog k G i).card : ℝ) ≤ 2 * blockBudget k :=
    (Nat.cast_le.mpr (catalog_le G i)).trans (mem_filter.mp hi).2
  have he : (fun o => ∀ j ∈ S, j ∉ freeAt b.E b.draw G i o) =
      (fun o => ∀ j ∈ S, ¬ Free (b.E o) b.draw (catalog k G i) j) := by
    funext o
    simp only [free_local_iff b.E b.draw b.geom.full]
  rw [he]
  exact b.specified _ hsmall S hs

open Filter

/-- The input is chosen before m and the sampling law before the piece. -/
theorem of_blocks (blocks : ∀ᶠ k : ℕ in atTop, Nonempty (Block k)) :
    TheoremOne (1/512000) := by
  filter_upwards [blocks, eventually_ge_atTop 2000] with k hb hk
  obtain ⟨b⟩ := hb
  exact ⟨b.H, b.input, fun _ hm => b.onePiece hk hm⟩

theorem no_uniform_base_of_blocks (blocks : ∀ᶠ k : ℕ in atTop, Nonempty (Block k)) :
    ¬ UniformBase :=
  no_uniform_base (by norm_num : (0 : ℝ) < 1/512000) (of_blocks blocks)

end
end Flagship.Template
