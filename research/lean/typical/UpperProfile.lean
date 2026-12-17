import SmallErrors

/-!
# The matching construction via input-independent vertex masks
-/
namespace Typical.Profile
open Finset Extensions Moments Packing Signal Induced Trim Filter
open scoped Classical Topology
noncomputable section
variable {k n : ℕ} {α b γ ε : ℝ} {err : ℕ → ℝ} {M : ℕ → ℕ}

def TailOK (k : ℕ) (γ : ℝ) (err : ℕ → ℝ) : Prop :=
  WHP k fun n H => ((tail (cutoff k γ n) H).card:ℝ) ≤
    err n*(solutions (edges n k) H).card

theorem tail_ok (hk : 2 ≤ k) (hb : 1 ≤ b) (hg : b < γ)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n)
    (hs : b = boundary k ∨ AtLeast k b err) : TailOK k γ err := by
  rcases hs with rfl|hs
  · apply (no_large hk hg).mono
    filter_upwards [hd] with n he H hH
    rw [hH,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨x,hx,hx'⟩ := exists_between hg
  have h := strict hk hb hx
  let v := (shape k b-shape k x)/3
  have hv : 0 < v := by unfold v; linarith
  let c := gap k b + v
  have hc : gap k b < c := lt_add_of_pos_right _ hv
  apply WHP.mono ((tail_upper hk (hb.trans_lt hx) hx' hv).and (solutions_lower hk hv))
  filter_upwards [hs c hc,hd] with n herr hd' H hH
  apply hH.1.trans
  apply le_trans _ (mul_le_mul herr hH.2 (Real.exp_pos _).le hd')
  unfold sizeExp
  rw [← Real.exp_add]
  apply le_of_eq
  congr 1
  unfold c v gap
  ring

def Upper (k : ℕ) (M : ℕ → ℕ) (err : ℕ → ℝ) (d : ℝ) : Prop :=
  ∃ (D : ∀ n, Dictionary n) (η : ℕ → ℝ), (∀ n, 0 < η n) ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, ((D n).card:ℝ) ≤ (2:ℝ)^((d+η n)*n.choose k)) ∧
    Tendsto (fun n => prob (successes (edges n k) (D n) (M n) (err n))) atTop (𝓝 1)

theorem full_upper (k : ℕ) (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n) : Upper k M err 1 := by
  apply Partial.collect
  intro ε he
  refine ⟨fun n => dictionary n k n,?_,?_⟩
  · filter_upwards [hM] with n hn
    apply (Nat.cast_le.mpr (full_input n k hn).1 :
      ((dictionary n k n).card : ℝ) ≤ _).trans
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · apply tendsto_const_nhds.congr'
    filter_upwards [hM,hd] with n hn hd'
    have h : successes (edges n k) (dictionary n k n) (M n) 0 = univ :=
      eq_univ_of_forall fun H => mem_filter.mpr ⟨mem_univ _,(full_input n k hn).2 H⟩
    apply le_antisymm _ (prob_le_one _)
    have hle := success_mono (D:=dictionary n k n) (k:=k) (M:=M n) hd'
    rwa [h,prob_univ] at hle

theorem induce (hk : 2 ≤ k) (ha : 0 < α) (hb : 1 ≤ b)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α))
    (ht : ∀ γ, b < γ → TailOK k γ err) :
    Upper k M err (cost k α b) := by
  apply Partial.collect
  intro ε he
  have hb₀ : 0 < b := by linarith
  obtain ⟨a,β,u₀,u,ha',hβ,hp,hu,hu1,hc,hbit⟩ := slack k (div_pos ha hb₀) he
  have hγ : b < β*b := lt_mul_of_one_lt_left hb₀ hβ
  have hj := eventual_design hk hM rate ((lt_div_iff₀ hb₀).mp ha')
    (hb.trans_lt hγ) hp hu hu1 (by linarith only [mul_pos hc hb₀])
  refine ⟨fun n => dictionary n k (maskSize u n),?_,?_⟩
  · filter_upwards [hj,metadata_small hk (show 0 < ε/2 by positivity),
      eventually_gt_atTop (0:ℕ)] with n h hn hn0
    have hu' : (maskSize u n:ℝ) ≤ u*n :=
      Nat.floor_le (mul_nonneg (hp.trans hu).le (Nat.cast_nonneg _))
    apply (dictionary_bits hn0 h.2.1 hu' k).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    unfold cost
    linarith [mul_le_mul_of_nonneg_right hbit.le (Nat.cast_nonneg (n.choose k) : (0:ℝ) ≤ _)]
  · apply WHP.success (show WHP k _ from ht _ hγ)
    filter_upwards [hj] with n h H hH
    obtain ⟨_,_,_,hc'⟩ := design_cover h.1 h.2.1 h.2.2 k
    obtain ⟨B,hB,hc,hsub,homit,_⟩ := hc' H
    apply mem_filter.mpr
    refine ⟨mem_univ _,B,hB,hc,?_⟩
    rw [distance,sdiff_eq_empty_iff_subset.mpr hsub,card_empty,Nat.add_zero]
    exact (Nat.cast_le.mpr (card_le_card homit)).trans hH

theorem upper_profile (hk : 2 ≤ k) (ha : 0 ≤ α) (hb : 1 ≤ b)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n)
    (hs : b = boundary k ∨ AtLeast k b err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale k n) atTop (𝓝 α)) :
    Upper k M err (cost k α b) := by
  rcases ha.eq_or_lt with h|h
  · subst α
    simp only [cost,zero_div,mul_zero,Real.exp_zero]
    exact full_upper k hM hd
  exact induce hk h hb hM rate (fun _ hγ => tail_ok hk hb hγ hd hs)

end
end Typical.Profile
