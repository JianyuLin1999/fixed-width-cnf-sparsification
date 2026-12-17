import ProfileDifferential

/-!
# High intensity gives the full coefficient for a weighted hypergraph
-/
namespace Flagship.Containers.Routing.Profile
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}

theorem interval (hr : ranked H W d) (ha : 0 < a) (hat : a < T)
    (hw : ∀ v ∈ W, 0 < w v) :
    ∃ G, Covers G H ∧ (T-a)*Real.exp (-(d/a))*Fragments.price w G ≤ Dloss H W w T := by
  have hz (x : ℝ) (hx : a ≤ x) := derivative hr.base (ha.trans_le hx) hw
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (Dloss H W w) (speed H W w) hat
    (fun x hx => (hz x hx.1).continuousAt.continuousWithinAt) (fun x hx => hz x hx.1.le)
  obtain ⟨G,hg,hh⟩ := derivative_cover hr (ha.trans hu.1) hw
  have h₀ : 0 ≤ Fragments.price w G := by
    apply sum_nonneg
    intro E he
    obtain ⟨F,hF,hE⟩ := (hg.2 _ he).2
    exact prod_nonneg fun v hv => (hw v ((hr F hF).2.1 (hE hv))).le
  have h₁ := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
    (Nat.cast_nonneg (α:=ℝ) d) ha hu.1.le))
  have h₂ := (mul_le_mul_of_nonneg_right h₁ h₀).trans hh
  rw [he,le_div_iff₀ (sub_pos.mpr hat)] at h₂
  exact ⟨G,hg,by linarith [(safe hr.base ha.le hw).2]⟩

theorem estimate (hr : ranked H W d) (hw : ∀ v ∈ W, 0 < w v)
    (hL : 1 ≤ L) (hT : 0 < T) (hd : 64*d*L^2 ≤ T) :
    ∃ G, Covers G H ∧
      survive H W w T ≤ Real.exp (-((1-1/(4*L))*T*Fragments.price w G)) := by
  have hl : 0 < L := by linarith
  let a := T/(8*L)
  have ha : 0 < a := by unfold a;positivity
  have hat : a < T := by unfold a;rw [div_lt_iff₀ (by positivity)];nlinarith
  obtain ⟨G,hg,h⟩ := interval hr ha hat hw
  have h₀ : 0 ≤ Fragments.price w G := by
    apply sum_nonneg
    intro E he
    obtain ⟨F,hF,hE⟩ := (hg.2 _ he).2
    exact prod_nonneg fun v hv => (hw v ((hr F hF).2.1 (hE hv))).le
  have hu : (d:ℝ)/a ≤ 1/(8*L) := by
    unfold a;field_simp;linarith
  have he : (1-1/(4*L))*T ≤ (T-a)*Real.exp (-(d/a)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _)
      (sub_nonneg.mpr hat.le))
    apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1) (sub_nonneg.mpr hat.le))
    unfold a;field_simp;linarith
  have hb := (mul_le_mul_of_nonneg_right he h₀).trans h
  refine ⟨G,hg,(Real.log_le_iff_le_exp (safe hr.base hT.le hw).1).mp ?_⟩
  unfold Dloss at hb
  linarith

end
end Flagship.Containers.Routing.Profile
