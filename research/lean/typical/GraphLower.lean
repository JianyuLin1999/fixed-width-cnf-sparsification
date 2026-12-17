import GraphRead

/-!
# Converse for arbitrary piece rates in graphs
-/
namespace Typical.Links
open Finset Extensions Signal Induced Trials Blocks Packing Profile Filter Moments Face Escape
open scoped Classical Topology
noncomputable section
variable {m : ℕ} {α a b ε δ : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem graph_slack (hα : α < ((m+1:ℕ):ℝ)*Real.log 2)
    (hb : 1 < b) (he : 0 < ε) :
    ∃ γ a, 1 < γ ∧ γ < b ∧ α < a ∧ a < ((m+1:ℕ):ℝ)*Real.log 2 ∧
      coefficient m α b-ε/4 < coefficient m a γ := by
  have hb' : b ≠ 0 := by linarith
  let d := coefficient m α b-ε/4
  have hd : d < coefficient m α b := sub_lt_self _ (by positivity)
  have hc : ContinuousAt (coefficient m α) b := by
    unfold coefficient charge
    fun_prop (disch:=assumption)
  have hlt : ∀ᶠ γ in 𝓝[<] b, γ < b := self_mem_nhdsWithin
  obtain ⟨γ,hg,hg₁,hg₂⟩ := (hlt.and (((eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds).and
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hd))).exists
  have h₀ : Continuous (fun u => coefficient m u γ) := by unfold coefficient charge; fun_prop
  have h₁ : ∀ᶠ u in 𝓝[>] α, α < u := self_mem_nhdsWithin
  obtain ⟨a,ha,ha',h⟩ := (h₁.and (((eventually_lt_nhds hα).filter_mono nhdsWithin_le_nhds).and
    ((h₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hg₂))).exists
  exact ⟨γ,a,hg₁,hg,ha,ha',h⟩

theorem coefficient_le (m : ℕ) (hα : 0 ≤ α) (hb : 1 ≤ b) : coefficient m α b ≤ 1 := by
  have hh := (div_nonneg hα (by linarith : 0 ≤ b)).trans (charge_ge m α hb)
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem lower (hα : 0 ≤ α) (hm : α < ((m+1:ℕ):ℝ)*Real.log 2)
    (hb : 1 < b) (hb' : b ≤ 2) (hs : AtMost 2 b err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    Lower 2 M err (coefficient m α b) := by
  intro ε he D hD
  obtain ⟨γ,a,hg,hg',ha,ha',hc⟩ := graph_slack hm hb he
  obtain ⟨z,hz,hz',hh⟩ := choose_tolerance he
  have hg2 := hg'.trans_le hb'
  apply Trim.on_layer (le_refl 2) hα ha (show 0 < γ by linarith) hg2.le
    (by simpa using hg2) (coefficient_le m hα hb.le) he hz hz' hh _ _ rate D hD
  · exact read hg hg2 hz (hα.trans_lt ha) ha' hc
  exact tiny_layer (le_refl 2) hg hg' hs a

theorem exact_lower_graph (hα : 0 ≤ α) (hm : α < ((m+1:ℕ):ℝ)*Real.log 2)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    Lower 2 M (fun _ => 0) (coefficient m α 2) :=
  lower hα hm (by norm_num) le_rfl (fun _ _ => Eventually.of_forall
    fun _ => (Real.exp_pos _).le) rate

theorem sharpest (α : ℝ) :
    α < ((⌊α/Real.log 2⌋₊+1:ℕ):ℝ)*Real.log 2 := by
  rw [← div_lt_iff₀ log2_pos,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem exact_all_rates (hα : 0 ≤ α)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    Lower 2 M (fun _ => 0) (coefficient ⌊α/Real.log 2⌋₊ α 2) :=
  exact_lower_graph hα (sharpest α) rate

end
end Typical.Links
