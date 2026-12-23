import WalkFunctions

/-!
# The product mean for many disjoint groups
-/
namespace Flagship.Containers.Routing.Half.Walk
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V Ω : Type*} [DecidableEq V] {H A G : Graph V} {W X E S : Finset V} {v : V}
variable {q p x y t a b c d h β : ℝ} {m k n r : ℕ} {w u z : V → ℝ}


variable {I : Type*} [DecidableEq I] {L : I → Finset V} {f : I → (V → ℕ) → ℝ}

omit [DecidableEq I] in
theorem local_product (s : Finset I) (hf : ∀ i, localTo (L i) (f i)) :
    localTo (s.biUnion L) (fun b => ∏ i ∈ s, f i b) := by
  intro b d h
  exact prod_congr rfl fun i hi => hf i b d
    (fun v hv => h v (mem_biUnion.mpr ⟨i,hi,hv⟩))

omit [DecidableEq I] in
theorem avg_product [Fintype V] (s : Finset I) (h : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hf : ∀ i, localTo (L i) (f i)) (b : I → ℝ) (he : ∀ i, avg m (f i) = b i) :
    avg m (fun b => ∏ i ∈ s, f i b) = ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avg]
  | @insert i s hi ih =>
    have hd : Disjoint (L i) (s.biUnion L) := by
      refine disjoint_left.mpr fun v hv hs => ?_
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hs
      exact disjoint_left.mp (h i j (by intro hh;exact hi (hh ▸ hj))) hv hh
    simp_rw [prod_insert hi]
    rw [factorize hd (hf i) (local_product s hf),he,ih]

end
end Flagship.Containers.Routing.Half.Walk
