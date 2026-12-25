import DyadGround

/-!
# A product law with arbitrary probabilities, including zero and one
-/
namespace Flagship.Containers.Routing.Precision.Dyad.Exact
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H G : Graph V} {W U X Y S C : Finset V}
variable {v i j : V} {w : V → ℝ} {f g : Finset V → ℝ}
variable {a b c d h k m p q r s t u x y z θ δ T : ℝ}

def toss (W : Finset V) (p : V → ℝ) (X : Finset V) :=
  (∏ v ∈ X, p v) * (∏ v ∈ W \ X, (1-p v))

theorem toss_nn {p : V → ℝ} (hp : ∀ v ∈ W, p v ∈ Set.Icc (0:ℝ) 1)
    (hx : X ⊆ W) : 0 ≤ toss W p X :=
  mul_nonneg (prod_nonneg fun v hv => (hp v (hx hv)).1)
    (prod_nonneg fun v hv => sub_nonneg.mpr (hp v (mem_sdiff.mp hv).1).2)

theorem toss_one (W : Finset V) (p : V → ℝ) : ∑ X ∈ W.powerset, toss W p X = 1 := by
  unfold toss
  rw [←prod_add]
  simp

theorem toss_all (p : V → ℝ) (hs : S ⊆ W) :
    ∑ X ∈ W.powerset, (toss W p X * if S ⊆ X then 1 else 0) = ∏ i ∈ S, p i := by
  let g := fun v => if v ∈ S then (0:ℝ) else 1-p v
  have he : ∏ v ∈ W, (p v + g v) = ∏ i ∈ S, p i := by
    rw [←inter_eq_right.mpr hs,←prod_ite_mem]
    apply prod_congr rfl
    intro v _
    by_cases h : v ∈ S <;> simp [g,h]
  rw [prod_add] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro X _
  split
  next h =>
    rw [mul_one]
    exact congrArg (_ * ·) (prod_congr rfl (fun v hv =>
      (if_neg (fun hh => (mem_sdiff.mp hv).2 (h hh))).symm))
  next h =>
    obtain ⟨v,hv,hn⟩ := not_subset.mp h
    rw [mul_zero,prod_eq_zero (mem_sdiff.mpr ⟨hs hv,hn⟩) (show g v = 0 from if_pos hv),
      mul_zero]

theorem toss_site (p : V → ℝ) (hv : v ∈ W) :
    ∑ X ∈ W.powerset, (toss W p X * if v ∈ X then 0 else 1) = 1 - p v := by
  have h := toss_all p (singleton_subset_iff.mpr hv)
  simp only [singleton_subset_iff,prod_singleton] at h
  refine Eq.trans ?_ (congrArg₂ (· - ·) (toss_one W p) h)
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro X _
  by_cases h' : v ∈ X <;> simp [h']

end
end Flagship.Containers.Routing.Precision.Dyad.Exact
