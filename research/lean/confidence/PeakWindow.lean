import PeakSlope

/-!
# A long-time window uniform in the number of vertices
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

structure Late (r : ℕ) (t ζ : ℝ) : Prop where
  pos : 0 < ζ
  small : ζ ≤ 1/64
  rank : (r:ℝ)*ζ ≤ 1
  time : 8192*((r:ℝ)+1) ≤ t*ζ^20

theorem late_of (hz : 0 < ζ) (hs : ζ ≤ 1/64) (hr : (r:ℝ)*ζ ≤ 1)
    (ht : 1 ≤ t*ζ^24) : Late r t ζ := by
  refine ⟨hz,hs,hr,?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos hz 4)
  rw [mul_assoc t,←pow_add]
  apply le_trans _ ht
  have hh := pow_le_pow_left₀ hz.le hs 3
  have ha : 0 ≤ (r:ℝ)*ζ+ζ := by positivity
  have hb := mul_le_mul (show (r:ℝ)*ζ+ζ ≤ 2 by linarith) hh (by positivity) (by norm_num)
  linarith

theorem Late.unit (h : Late r t ζ) : ζ ≤ 1 := by linarith [h.small]

theorem Late.tp (h : Late r t ζ) : 0 < t :=
  pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h.time) (pow_pos h.pos _).le

theorem Late.horizon (h : Late r t ζ) {i : ℕ} (hi : i ≤ 20) :
    8192*((r:ℝ)+1) ≤ t*ζ^i :=
  h.time.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.pos.le h.unit hi) h.tp.le)

theorem Late.day (h : Late r t ζ) : 8192 ≤ t := by
  have ha := h.horizon (i:=0) (by decide)
  rw [pow_zero,mul_one] at ha
  linarith [Nat.cast_nonneg (α:=ℝ) r]

theorem Late.fast (h : Late r t ζ) (hi : i ≤ r) (hu : t*ζ^10/32 ≤ u) :
    Real.exp ((i:ℝ)/u) ≤ 1+ζ^10/32 := by
  have ht := h.tp
  have hz := h.pos
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hh : (i:ℝ)/u ≤ ζ^10/64 := by
    apply (div_le_iff₀ hu').mpr
    have he := mul_le_mul_of_nonneg_left hu (pow_pos hz 10).le
    have hr : (i:ℝ) ≤ r := by exact_mod_cast hi
    linarith [h.time]
  have hb : ζ^10 ≤ 1 := pow_le_one₀ hz.le h.unit
  exact (chord (by positivity) (by linarith)).trans (by linarith [pow_pos hz 10])

end
end Flagship.Containers.Routing.Precision
