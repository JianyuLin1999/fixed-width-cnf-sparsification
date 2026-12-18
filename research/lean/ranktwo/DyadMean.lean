import DyadGround

/-!
# Elementary identities for the finite product average
-/
namespace Flagship.Containers.Routing.Precision.Dyad
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {σ θ η ρ θ₀ B₁ U₀ α₀ b₀ x₀ : ℝ} {y₀ : V}
open Real

omit [DecidableEq V] in
theorem mean_sum {J : Type*} (U : Finset J) (F : J → Finset V → ℝ) :
    mean W w t (fun X => ∑ i ∈ U, F i X) = ∑ i ∈ U, mean W w t (F i) := by
  unfold mean
  simp only [Finset.mul_sum]
  rw [sum_comm]

omit [DecidableEq V] in
theorem mean_add (f g : Finset V → ℝ) :
    mean W w t (fun X => f X + g X) = mean W w t f + mean W w t g := by
  simpa only [one_mul] using Profile.linear W w t 1 1 f g

omit [DecidableEq V] in
theorem mean_sub (f g : Finset V → ℝ) :
    mean W w t (fun X => f X - g X) = mean W w t f - mean W w t g := by
  simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using Profile.linear W w t 1 (-1) f g

omit [DecidableEq V] in
theorem mean_congr (h : ∀ X ⊆ W, f X = g X) : mean W w t f = mean W w t g := by
  unfold mean
  exact congrArg (_ * ·) (sum_congr rfl (fun i hi => congrArg (_ * ·)
    (h _ (mem_powerset.mp hi))))

def off (S X : Finset V) : ℝ := if Disjoint S X then 1 else 0

theorem off_one (hv : v ∈ W) (hp : 0 < p) :
    mean W (fun _ => 1) (-log p) (off {v}) = p := by
  unfold off
  rw [Profile.missing (singleton_subset_iff.mpr hv)]
  simp [exp_log hp]

theorem off_two (hv : v ∈ W) (hu : y₀ ∈ W) (hne : v ≠ y₀) (hp : 0 < p) :
    mean W (fun _ => 1) (-log p) (off {v,y₀}) = p^2 := by
  unfold off
  rw [Profile.missing (show ({v,y₀} : Finset V) ⊆ W from
    insert_subset hv (singleton_subset_iff.mpr hu)),
    sum_pair hne]
  rw [show -(-log p*(1+1)) = log p + log p by ring,exp_add,exp_log hp,sq]

theorem off_sum (hS : S ⊆ W) (hp : 0 < p) (w : V → ℝ) :
    mean W (fun _ => 1) (-log p) (fun X => ∑ v ∈ S \ X, w v) =
      p * ∑ v ∈ S, w v := by
  have he (X : Finset V) : ∑ v ∈ S \ X, w v =
      ∑ v ∈ S, w v * off {v} X := by
    rw [show S \ X = S.filter (fun v => v ∉ X) by ext;simp, sum_filter]
    apply sum_congr rfl
    intro v _
    simp [off,mul_ite]
  simp_rw [he]
  rw [mean_sum S (fun v X => w v * off {v} X),Finset.mul_sum]
  apply sum_congr rfl
  intro v hv
  simp only [Profile.times,off_one (hS hv) hp,mul_comm]

end
end Flagship.Containers.Routing.Precision.Dyad
