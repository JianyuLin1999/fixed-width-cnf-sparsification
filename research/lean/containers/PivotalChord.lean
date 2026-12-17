import PivotalSlope

/-!
# A finite exponential interpolation for the switching identity
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

theorem chord (hx : 0 ≤ x) (hy : x ≤ y) (hy' : 0 < y) (t : ℝ) :
    y * (Real.exp (x / y * t) - 1) ≤ x * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0)
    (div_nonneg hx hy'.le) (sub_nonneg.mpr ((div_le_one hy').mpr hy)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h
  have h₁ : Real.exp (x / y * t) - 1 ≤ x / y * (Real.exp t - 1) := by linarith
  refine (mul_le_mul_of_nonneg_left h₁ hy'.le).trans_eq ?_
  rw [←mul_assoc,mul_div_cancel₀ _ hy'.ne']

theorem bound_power (hk : k ≤ r) (hr : 0 < r) (hb : 0 < b) (hw : b ≤ w)
    (hq : 0 ≤ q) :
    r * w * ((1 + q/w)^k - 1) ≤ b * (Real.exp (r*q/b) - 1) * k := by
  have hw' := hb.trans_le hw
  have h := chord (show 0 ≤ k * b by positivity)
    (mul_le_mul (by exact_mod_cast hk : (k:ℝ) ≤ r) hw hb.le (by positivity))
    (by positivity) (r*q/b)
  have he : (k:ℝ)*b/(r*w)*(r*q/b) = k * (q/w) := by
    field_simp
  rw [he,Real.exp_nat_mul] at h
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + q/w)
      (show 1 + q/w ≤ Real.exp (q/w) by rw [add_comm]; exact Real.add_one_le_exp _) k)
      (1:ℝ)) (show 0 ≤ (r:ℝ)*w by positivity)).trans (h.trans_eq ?_)
  ring

theorem residual_cover (hx : Legal H X) : Covers (live H X) H := by
  constructor
  · intro E he
    obtain ⟨F,hf,hs⟩ := trim_cover (tails H X) (E \ X)
      (is_tail.mpr ⟨⟨_,he,rfl⟩,sdiff_nonempty.mpr (hx _ he)⟩)
    exact ⟨F,hf,hs.trans sdiff_subset⟩
  intro F hf
  obtain ⟨⟨E,he,he'⟩,hn⟩ := lives hf
  exact ⟨hn,E,he,he'.symm.subset.trans sdiff_subset⟩

end Pivotal

end
end Flagship.Containers.Routing
