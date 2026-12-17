import ListStep

/-!
# One extra full unit of charge outside bounded lists of anchors
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments
open scoped Classical Topology
noncomputable section
variable {n i s h m K t j : ℕ} {H R : Graph n 2} {A F : Finset (Point n)} {X B : Point n}
variable {x y z u d a b γ C D T : ℝ}


theorem list_slack (ha : a < ((m+1+1:ℕ):ℝ)*Real.log 2)
    (hf : d < coefficient m a γ) (hg : 1 < γ) :
    ∃ b z, a-Real.log 2 < b ∧ b < ((m+1:ℕ):ℝ)*Real.log 2 ∧
      d < z ∧ z < coefficient m b γ ∧ (∀ l, m = l+1 → 4*d < coefficient l b γ) := by
  have hh : a-Real.log 2 < ((m+1:ℕ):ℝ)*Real.log 2 := by push_cast at ha ⊢; linarith
  have hl : a-Real.log 2 < a := by linarith [log2_pos]
  have hv : ∀ᶠ b in 𝓝[>] (a-Real.log 2), ∀ l : ℕ, m = l+1 → 4*d < coefficient l b γ := by
    cases m with
    | zero => exact Eventually.of_forall fun _ _ h => by omega
    | succ m =>
      have hz : 4*d < coefficient m (a-Real.log 2) γ := by
        rw [← coefficient_shift]
        exact mul_lt_mul_of_pos_left hf (by norm_num)
      have hc : Continuous (fun b => coefficient m b γ) := by unfold coefficient charge; fun_prop
      filter_upwards [(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hz]
        with b hb l he
      have he' : m = l := by omega
      subst l
      exact hb
  have h₁ : ∀ᶠ b in 𝓝[>] (a-Real.log 2), a-Real.log 2 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hb',hb'',hw⟩ := (h₁.and
    (((eventually_lt_nhds hh).filter_mono nhdsWithin_le_nhds).and
    (((eventually_lt_nhds hl).filter_mono nhdsWithin_le_nhds).and hv))).exists
  have hbz : d < coefficient m b γ := by
    apply hf.trans_le
    unfold coefficient charge
    have he := div_le_div_of_nonneg_right (sub_le_sub hb''.le (le_refl ((m:ℝ)*Real.log 2)))
      (by linarith : 0 ≤ γ)
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨z,hz,hz'⟩ := exists_between hbz
  exact ⟨b,z,hb,hb',hz,hz',hw⟩

theorem bounded_anchors (hg : 1 < γ) (hg' : γ < 2) (i : ℕ)
    (ha : ((m+1:ℕ):ℝ)*Real.log 2 ≤ a) (ha' : a < ((m+1+1:ℕ):ℝ)*Real.log 2)
    (hd : 0 < d) (hd' : d < coefficient m a γ) :
    ListBounds i (m+1) γ a d := by
  induction m using Nat.strong_induction_on generalizing i a d with
  | h m ih =>
    have ha₀ := (mul_nonneg (Nat.cast_nonneg _) log2_pos.le).trans ha
    obtain ⟨C,hC,hc,hde⟩ := charge_pay m hg ha₀ hd'
    obtain ⟨b,z,hb,hb',hz,hz',hw⟩ := list_slack ha' hd' hg
    apply list_step hg hg' hC hc hb hd hde hz _ (link_bound hg hg' _ hb' (hd.trans hz) hz')
    cases m with
    | zero => exact zero_list _ _ _ _
    | succ m =>
      have hl : ((m+1:ℕ):ℝ)*Real.log 2 ≤ b := by push_cast at ha ⊢;linarith
      exact ih m (by omega) _ hl hb' (by positivity) (hw m rfl)

end
end Typical.Links
