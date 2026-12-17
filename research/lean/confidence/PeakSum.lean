import PeakSaving

/-!
# Paying for a single step of the rank induction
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

theorem Late.rbound (h : Late r t ζ) (hi : i ≤ r) : (i:ℝ)*ζ ≤ 1 :=
  le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.pos.le) h.rank

theorem Late.charge (h : Late r t ζ) (hi : i ≤ r) :
    1+2*ζ^3+(i:ℝ)*(1+8*ζ^2)/(1-ζ^3) ≤ ((i:ℝ)+1)*(1+8*ζ^2) := by
  have hz := h.pos
  have hu : 1+8*ζ^2 ≤ 2 := by linarith [pow_le_pow_left₀ hz.le h.small 2]
  have hj : ζ^3 ≤ ζ^2 := pow_le_pow_of_le_one hz.le h.unit (by decide)
  have hk : ζ^3 ≤ 1/2 := by linarith [pow_le_pow_left₀ hz.le h.small 3]
  have ha := mul_le_mul_of_nonneg_right hu (show 0 ≤ (i:ℝ)*ζ^3 by positivity)
  have hb := mul_le_mul_of_nonneg_right (h.rbound hi) (sq_nonneg ζ)
  have hc : (i:ℝ)*(1+8*ζ^2)/(1-ζ^3) ≤ (i:ℝ)*(1+8*ζ^2)+4*ζ^2 := by
    rw [div_le_iff₀ (sub_pos.mpr h.low)]
    linarith [mul_le_mul_of_nonneg_left hk (sq_nonneg ζ)]
  linarith [sq_nonneg ζ]

theorem large_sites (h : Late r t ζ) (hr : ranked H W r) (hw : ∀ v, 0 < w v)
    (hc : Costly H w T) (hs : S ⊆ W) (hm : ζ/16 ≤ ∑ v ∈ S, w v)
    (hb : ∀ v ∈ S, survive (H ∪ branch K S v) W w t ≤ B₀)
    (hd : ∀ v ∈ S, survive (branch K S v) (W \ S) w t ≤ Real.exp (-((1-2*ζ^9)*t))) :
    survive (H ∪ K) W w t ≤ Real.exp (-(t*T)) + 2*ζ^3*Real.exp (-t) + B₀/(1-ζ^3) := by
  let s := ∑ v ∈ S, w v
  have hz := h.pos
  have ht := h.tp
  have hh : 0 < s := lt_of_lt_of_le (by positivity) hm
  have ha := sub_pos.mpr h.low
  have ht' := mul_pos ht hh
  have hu := marked_bound hw ht (pow_pos hz 3).le (mul_pos ha ht') hs rfl hb hd
  have he : ((1-ζ^3)*(t*s))⁻¹*(t*s*B₀) = B₀/(1-ζ^3) := by
    field_simp
  rw [he] at hu
  have hb' := hu.trans (add_le_add le_rfl (h.saving hm))
  exact (avoid h hr hw hc hs subset_union_left hm).trans (by linarith)

end
end Flagship.Containers.Routing.Precision
