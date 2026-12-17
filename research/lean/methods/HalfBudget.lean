import HalfStep
import ReachAt

/-!
# The budget for a binary restriction sequence
-/
namespace Flagship.Containers.Routing.Half
open Finset Function Fragments Sprinkle
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W X Y S : Finset V}
variable {q p K x y t a s δ : ℝ} {m k n r : ℕ}


theorem small_scale (ht : 0 < t) (hu : t ≤ 1) :
    ∃ m : ℕ, let s := (1/2:ℝ)^(m+1); s ≤ t/16 ∧ t/32 ≤ s := by
  have he := exists_pow_lt_of_lt_one (show 0 < t/16 by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  have hv := Nat.find_spec he
  have hn : 0 < Nat.find he := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,pow_zero] at hv
    linarith
  refine ⟨Nat.find he - 1,?_⟩
  dsimp only
  have hv' : t/16 ≤ (1/2:ℝ)^(Nat.find he - 1) :=
    le_of_not_gt (Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega))
  constructor
  · rw [Nat.sub_add_cancel hn]
    exact hv.le
  · rw [pow_succ]
    linarith

theorem multiples (ha : 0 < a) (hc : chance a ≤ t/16) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ n : ℕ, n*(2*a) ≤ t ∧ 9*t ≤ 32*(n*chance a) := by
  have h₁ := (div_le_iff₀ (show 0 < a+1 by linarith)).mp (chance_lower ha.le)
  have h₂ : 15*a ≤ 16*chance a := by nlinarith
  let n := ⌊t/(2*a)⌋₊
  have hn : (n:ℝ) ≤ t/(2*a) := Nat.floor_le (by positivity)
  have hn' : t/(2*a) < (n:ℝ) + 1 := Nat.lt_floor_add_one _
  have h₀ : 0 < 2*a := by positivity
  refine ⟨n,(le_div_iff₀ h₀).mp hn,?_⟩
  nlinarith [(div_lt_iff₀ h₀).mp hn',mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) n)]

theorem more_time (hb : Based H W) (ha : 0 ≤ a) (ht : a ≤ t) :
    D H W a ∅ ≤ D H W t ∅ := by
  have he : (law W (t-a) fun X => Sprinkle.Z H W a X) = Sprinkle.Z H W t ∅ := by
    simp only [Sprinkle.Z,empty_union,law_union,sub_add_cancel]
  have h := law_mono (sub_nonneg.mpr ht) (fun X (_ : X ⊆ W) =>
    Z_anti ha H W (empty_subset X))
  rw [he,law_const] at h
  exact neg_le_neg (Real.log_le_log (Z_pos (ha.trans ht) hb.empty_ok W) h)

theorem sampled (h : Step V r K) (hK : 0 < K) (hr : ranked H W r) (hq : 0 < q)
    (ha : 0 < a) (hc : chance a = (1/2:ℝ)^(m+1))
    (hb : 64*K*q ≤ chance a) :
    8 * chance a * τ q H ≤ 9*q*law W a (edits H) := by
  let u := 2^(m+1)*q
  have hu : 0 < u := by unfold u;positivity
  have he : chance a * u = q := by
    rw [hc,one_div_pow]
    unfold u
    field_simp
  have hl : 64*K*u ≤ 1 := by
    apply le_of_mul_le_mul_left _ (chance_pos ha)
    rw [mul_one,←mul_assoc, mul_right_comm, mul_assoc]
    nlinarith [congrArg (fun z : ℝ => K*z) he]
  have ht : Real.sqrt (K*u) ≤ 1/8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h₁ : q ≤ ticket K q := by
    unfold ticket
    nlinarith [Real.sqrt_nonneg (K*q)]
  have h₂ : τ q H ≤ ticket K u * law W a (edits H) := by
    refine (cost_mono hr.base hq.le h₁).trans ((iterate h hK hr hq hc hl).trans ?_)
    rw [←law_scale]
    exact law_mono ha.le fun X _ => by_edits hr (by unfold ticket; positivity) X
  have he' : 8 * chance a * ticket K u ≤ 9*q := by
    rw [ticket,←mul_assoc, mul_assoc 8,he]
    nlinarith
  refine (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8 * chance a by
    exact mul_nonneg (by norm_num) (chance_nn ha.le))).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right he' (law_nn ha.le (fun X => by unfold edits;positivity) W)

end
end Flagship.Containers.Routing.Half
