import BlockPeak

/-!
# Two-sided bounds for the probability of hitting every row
-/
namespace Flagship.Containers.Routing.Transversal
open Finset Function Fragments
open Rounding (weight mean product Valid)
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A C G B : Graph V}
variable {W X Y Z E F S T P R D U J : Finset V} {v u i : V}
variable {a t x c y d : ℝ} {k n m r l j : ℕ}
variable {z q p h w : V → ℝ} {b f g : Finset V → ℝ}

def chance (H : Graph V) (W : Finset V) (p : V → ℝ) :=
  mean W p (fun R => if meets H R then 1 else 0)

def termWeight (H : Graph V) (W : Finset V) (q : V → ℝ) :=
  ∑ R ∈ terms H W, product q R

omit [DecidableEq V] in
theorem existence (h : meets H X) (hw : X ⊆ W) :
    ∃ S ∈ terms H W, S ⊆ X := by
  let A := X.powerset.filter (meets H)
  have ha : X ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨S,hs,hmin⟩ := A.exists_min_image card ⟨X,ha⟩
  obtain ⟨hs,hS⟩ := mem_filter.mp hs
  have ht := mem_powerset.mp hs
  refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (ht.trans hw),hS,?_⟩,ht⟩
  intro R hr hh
  exact eq_of_subset_of_card_le hr
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (hr.trans ht),hh⟩))

theorem chance_lb (hp : Valid p) (hq : ∀ v, 0 ≤ q v) (hh : feasible H p q) (W : Finset V) :
    termWeight H W q ≤ chance H W p := by
  have h : majorizes (terms H W) W (fun _ => 1) (fun R => if meets H R then 1 else 0) := by
    refine ⟨fun _ _ => by dsimp only; split <;> norm_num,?_⟩
    intro R _ S hs hh
    dsimp only
    rw [if_pos (mono (terms_ready H W _ hs).2.1 hh)]
  simpa only [mass,mul_one,termWeight,chance] using
    domination hp hq hh (terms_ready H W) (fun _ => zero_le_one) h

theorem chance_ub (hp : Valid p) (H : Graph V) (W : Finset V) :
    chance H W p ≤ termWeight H W p := by
  let g (S Q : Finset V) := if S ⊆ Q then (1:ℝ) else 0
  have ht : termWeight H W p = mean W p (fun Q => ∑ S ∈ terms H W, g S Q) := by
    rw [Rounding.linear W p g]
    exact sum_congr rfl fun S hs => (Rounding.present (terms_ready H W S hs).1 p).symm
  rw [ht]
  apply Rounding.compare hp
  intro Q hQ
  have hh (S : Finset V) (_ : S ∈ terms H W) : 0 ≤ g S Q := by
    unfold g
    split <;> norm_num
  by_cases hm : meets H Q
  · obtain ⟨S,hs,hu⟩ := existence hm (mem_powerset.mp hQ)
    have hx := single_le_sum hh hs
    simpa only [g,hu,hm,↓reduceIte] using hx
  simp only [hm,↓reduceIte]
  exact sum_nonneg hh

end
end Flagship.Containers.Routing.Transversal
