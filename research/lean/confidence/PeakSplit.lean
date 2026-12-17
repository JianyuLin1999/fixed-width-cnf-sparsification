import PeakRare

/-!
# The marked event at a large or a small count
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}
variable {γ ρ θ ξ η ζ μ σ : ℝ}

theorem separate (ha : 0 ≤ a) (hc : 0 < c) (hy : 0 ≤ y) :
    1 ≤ c⁻¹*y + Real.exp (a*c) * Real.exp (-a*y) := by
  rw [←Real.exp_add]
  rcases le_total c y with h|h
  · have hh := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le
    rw [inv_mul_cancel₀ hc.ne'] at hh
    exact hh.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  apply le_add_of_nonneg_of_le (mul_nonneg (inv_pos.mpr hc).le hy)
  exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h ha])

theorem separate_point (hw : ∀ v, 0 < w v) (ht : 0 < t) (ha : 0 ≤ a) (hc : 0 < c)
    (H : Graph V) (S X : Finset V) :
    uses_site H S X ≤ c⁻¹*(countRate w t (S ∩ X)*okay H X) +
      Real.exp (a*c)*(Real.exp (-a*countRate w t (S ∩ X))*uses_site H S X) := by
  have hm : 0 ≤ countRate w t (S ∩ X) :=
    sum_nonneg fun v _ => hit_nonneg (mul_pos ht (hw v))
  by_cases h : Disjoint S X
  · simp only [uses_site,if_pos h,mul_zero,add_zero,okay]
    split
    · exact mul_nonneg (inv_pos.mpr hc).le (by simpa)
    simp
  simp only [uses_site,if_neg h,okay]
  split
  · simpa only [mul_one] using separate ha hc hm
  simp

theorem marked_bound (hw : ∀ v, 0 < w v) (ht : 0 < t) (ha : 0 ≤ a) (hc : 0 < c)
    (hs : S ⊆ W) (he : s = ∑ v ∈ S, w v)
    (hb : ∀ v ∈ S, survive (H ∪ branch K S v) W w t ≤ B₀)
    (hd : ∀ v ∈ S, survive (branch K S v) (W \ S) w t ≤ Real.exp (-x)) :
    mean W w t (uses_site (H ∪ K) S) ≤
      c⁻¹*(t*s*B₀) + Real.exp (a*c - x - t*s + Real.exp (-a)*t*s) := by
  have hu := Profile.monotone (W:=W) ht.le (fun v _ => (hw v).le)
    (fun X _ => separate_point hw ht ha hc (H ∪ K) S X)
  rw [Profile.linear] at hu
  have hy := counting hw ht hs hb
  rw [←he] at hy
  apply hu.trans
  refine add_le_add (mul_le_mul_of_nonneg_left hy (inv_pos.mpr hc).le) ?_
  apply (mul_le_mul_of_nonneg_left (rare hw ht ha hs hd H he) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr (le_of_eq (by ring))

end
end Flagship.Containers.Routing.Precision
