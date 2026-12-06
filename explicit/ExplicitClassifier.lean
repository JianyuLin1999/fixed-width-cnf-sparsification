import ExplicitPrime
import Mathlib.LinearAlgebra.Lagrange

/-! The edge predicate used by the deterministic generator. -/
namespace ExplicitCNF
open Finset Polynomial
open scoped Classical
variable {F X : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]

/-- Coefficient of degree k-1 in the interpolant on distinct columns. -/
noncomputable def topScore (x : X ↪ F) (e : Finset (X × F)) : F :=
  ∑ i ∈ e, i.2 / ∏ j ∈ e.erase i, (x i.1 - x j.1)

omit [Fintype F] in
theorem graph_topScore {r : ℕ} (x : X ↪ F) (e : Finset (X × F))
    (size : e.card=r+1) (f : Fin (r+1) → F) (inside : e ⊆ graph x f) :
    topScore x e = f (Fin.last r) := by
  have inj : Set.InjOn (fun i : X×F => x i.1) e := by
    intro a ha b hb h
    exact cols_inj x inside ha hb (x.injective h)
  have deg := poly_degree f
  have mh := Lagrange.coeff_eq_sum (s:=e) (v:=fun i : X×F => x i.1) inj
    (P:=poly f) (size.symm ▸ deg)
  have same : (poly f).coeff r = f (Fin.last r) :=
    congrFun ((degreeLTEquiv F (r+1)).apply_symm_apply f) (Fin.last r)
  rw [size, Nat.add_sub_cancel] at mh
  rw [←same, mh]
  apply sum_congr rfl
  intro i hi
  rw [(mem_graph x f i.1 i.2).mp (inside hi)]
  
omit [Fintype F] in
theorem transverse_exists_interpolant {r : ℕ} (x : X ↪ F) (e : Finset (X×F))
    (size : e.card=r+1) (col : Set.InjOn Prod.fst (↑e : Set (X×F))) :
    ∃ f : Fin (r+1) → F, e ⊆ graph x f := by
  have inj : Set.InjOn (fun i : X×F => x i.1) e := by
    intro a ha b hb h
    exact col ha hb (x.injective h)
  let g := Lagrange.interpolate e (fun i : X×F => x i.1) Prod.snd
  have deg : g.degree < r+1 := by
    have h := Lagrange.degree_interpolate_lt Prod.snd inj
    rw [size] at h
    simpa [g] using h
  let g' : degreeLT F (r+1) := ⟨g,mem_degreeLT.mpr deg⟩
  let f := degreeLTEquiv F (r+1) g'
  have eq : poly f = g := congrArg Subtype.val ((degreeLTEquiv F (r+1)).symm_apply_apply g')
  refine ⟨f,?_⟩
  rintro ⟨c,y⟩ hi
  apply (mem_graph x f c y).mpr
  rw [eq]
  exact Lagrange.eval_interpolate_at_node Prod.snd inj hi

/-- All colliding point sets are clauses. Among sets on distinct columns,
a clause is issued exactly when the k-1 degree coefficient is outside B. -/
theorem holes_iff_classifier {r : ℕ} (x : X ↪ F) (B : Finset F) (e : Finset (X×F))
    (size : e.card=r+1) : e ∈ holes x (seeds r B) ↔
      ¬ (Set.InjOn Prod.fst (↑e : Set (X×F)) ∧ topScore x e ∈ B) := by
  classical
  have levelE : e ∈ Phase9.LocalBarrier.level (V:=X×F) (r+1) :=
    mem_powersetCard.mpr ⟨subset_univ _,size⟩
  rw [holes, mem_sdiff, and_iff_right levelE]
  apply not_congr
  constructor
  · intro hu
    obtain ⟨f,hf,he⟩ := mem_biUnion.mp hu
    have inside := (mem_powersetCard.mp he).1
    exact ⟨cols_inj x inside, (graph_topScore x e size f inside).symm ▸ (mem_seeds B f).mp hf⟩
  · rintro ⟨col,h⟩
    obtain ⟨f,hf⟩ := transverse_exists_interpolant x e size col
    exact mem_biUnion.mpr ⟨f,(mem_seeds B f).mpr (graph_topScore x e size f hf ▸ h),
      mem_powersetCard.mpr ⟨hf,size⟩⟩

theorem initialCols_val {s p : ℕ} [Fact p.Prime] (hp : s≤p) (c : Fin s) :
    (initialCols hp c).val = c.val := by
  cases p with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ p => rfl

theorem mem_halfField_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    a ∈ halfField p ↔ a.val < p/2 := by
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_map.mp h
    rw [initialCols_val]
    exact c.isLt
  · intro h
    refine mem_map.mpr ⟨⟨a.val,h⟩,mem_univ _,?_⟩
    apply ZMod.val_injective p
    exact initialCols_val _ _

/-- The entry point using numeric representatives, as in the DIMACS generator. -/
theorem holes_iff_dimacs {p s r : ℕ} [Fact p.Prime] (hp : s≤p)
    (e : Finset (Fin s × ZMod p)) (size : e.card=r+1) :
    e ∈ holes (initialCols hp) (coeffs p r) ↔
      (¬ Set.InjOn Prod.fst (↑e : Set (Fin s × ZMod p))) ∨
        p/2 ≤ (topScore (initialCols hp) e).val := by
  rw [coeffs, holes_iff_classifier _ _ _ size, mem_halfField_iff]
  by_cases h : Set.InjOn Prod.fst (↑e : Set (Fin s × ZMod p)) <;> simp [h]

/-- Zero-based variable numbering; DIMACS adds one to its result. -/
def dimacsIndex (t s p : ℕ) [Fact p.Prime] :
    (Fin t × (Fin s × ZMod p)) ≃ Fin (t*(s*p)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (ZMod.finEquiv p).toEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv

theorem dimacsIndex_val {t s p : ℕ} [Fact p.Prime] (j : Fin t) (c : Fin s) (y : ZMod p) :
    (dimacsIndex t s p (j,c,y)).val = j.val*(s*p)+c.val*p+y.val := by
  cases p with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ p =>
    change (y.val+(p+1)*c.val)+(s*(p+1))*j.val = _
    ring

/-- The clause count in the DIMACS header for one block. -/
theorem dimacsClauseCount {s p r : ℕ} [Fact p.Prime] (hp : s≤p) :
    (holes (initialCols hp) (coeffs p r)).card =
      (s*p).choose (r+1) - (p/2)*p^r*s.choose (r+1) := by
  classical
  unfold holes
  rw [card_sdiff_of_subset (used_sub _ _), card_used]
  simp [Phase9.LocalBarrier.level, coeffs, card_seeds, ZMod.card]

#print axioms dimacsIndex_val
#print axioms dimacsClauseCount
#print axioms holes_iff_classifier
#print axioms holes_iff_dimacs
end ExplicitCNF
