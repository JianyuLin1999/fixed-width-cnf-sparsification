import ExchangeAmplify

/-!
# Scaling an intersection probability by a number in the unit interval
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

theorem chance_top (x : ℝ) : chance x < 1 := by
  rw [chance]
  linarith [Real.exp_pos (-x)]

theorem chance_increasing : Monotone chance :=
  fun _ _ hh => sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hh)) _

theorem chance_exp (a x : ℝ) : chance (a*x) = 1 - (Real.exp (-a))^x := by
  rw [chance,←neg_mul,Real.exp_mul]

theorem scale_one (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : chance c ≤ chance a * y) :
    chance (c*x) ≤ chance (a*x) * y := by
  have hv : y * Real.exp (-a) + (1-y) * 1 ≤ Real.exp (-c) := by
    unfold chance at h
    linarith
  have h₀ : 0 ≤ 1-y := by linarith
  have hw := (Real.concaveOn_rpow hx hx').2
    (show Real.exp (-a) ∈ Set.Ici (0:ℝ) from (Real.exp_pos _).le)
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) from (zero_le_one : (0:ℝ) ≤ 1))
    hy h₀ (show y+(1-y)=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow] at hw
  have hh := hw.trans (Real.rpow_le_rpow (by positivity) hv hx)
  rw [chance_exp,chance_exp]
  linarith

theorem convex_pair {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hw : 0 ≤ w) (ha : w ≤ a) (hb : w ≤ b) (hc : c+w=a+b) :
    f a + f b ≤ f c + f w := by
  rcases eq_or_lt_of_le (show w ≤ c by linarith) with h|h
  · rw [show a=w by linarith,show b=w by linarith,h]
  let u := (a-w)/(c-w)
  have hd : 0 < c-w := by linarith
  have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hz : u ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : u*c+(1-u)*w = a := by unfold u; field_simp; ring
  have hp : (1-u)*c+u*w = b := by linarith
  have h₁ := hf.2 (show c ∈ Set.Ici (0:ℝ) from hw.trans h.le)
    (show w ∈ Set.Ici (0:ℝ) from hw) hu (sub_nonneg.mpr hz) (by ring)
  have h₂ := hf.2 (show c ∈ Set.Ici (0:ℝ) from hw.trans h.le)
    (show w ∈ Set.Ici (0:ℝ) from hw) (sub_nonneg.mpr hz) hu (by ring)
  simp only [smul_eq_mul,he,hp] at h₁ h₂
  linarith



end
end Flagship.Containers.Routing
