import Copies

/-!
# Anchored dictionaries and the piecewise graph law
-/
namespace Typical.Tables
open Finset Extensions Signal Induced Links Filter Blocks Profile
open scoped Classical Topology
noncomputable section
variable {m : ℕ} {α b ε : ℝ} {M : ℕ → ℕ} {err : ℕ → ℝ}

theorem upper (hα : m*Real.log 2 < α) (hb : 1 ≤ b)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (ht : ∀ γ, b < γ → TailOK 2 γ err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    Upper 2 M err (coefficient m α b) := by
  apply Partial.collect
  intro ε he
  obtain ⟨a,γ,u,v,w,ha,ha',hg,hu,hv,hw,hw',hc,hbits⟩ := table_slack hα hb he
  have hu₀ := (Links.ratio_pos m).trans hu
  have hg₀ : 0 < γ := by linarith
  have hp := design_power hu₀ hv hw hw' hg₀ hc
  have hq := anchor_budget ha ha' hM rate
  refine ⟨fun n => dict n 2 (widthBits (u*w) n),
    width_bound he (mul_pos hu₀ (hv.trans hw)) hbits,?_⟩
  apply WHP.success ((anchor_whp hu).and (show WHP 2 _ from ht γ hg))
  filter_upwards [hp,hq] with n hdesign hbudget H hH
  obtain ⟨⟨hX,hY⟩,htail⟩ := hH
  have hcov (X) (hx : X ∈ layer m H) :=
    restrict_design hdesign (hY X (mem_filter.mp hx).2)
  exact mem_filter.mpr ⟨mem_univ _,((all_anchors hX le_rfl hcov).more hbudget).represents htail⟩

theorem whole (m : ℕ) (hM : ∀ᶠ n : ℕ in atTop, n.choose m ≤ M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n) :
    Upper 2 M err (Links.ratio m^2) := by
  apply Partial.collect
  intro ε he
  obtain ⟨u,hu,h⟩ := width_slack (u:=Links.ratio m) (w:=1) (d:=Links.ratio m^2+ε/2)
    (by rw [mul_one]; linarith)
  rw [mul_one] at h
  refine ⟨fun n => dict n 2 (widthBits u n),
    width_bound he ((Links.ratio_pos m).trans hu) h,?_⟩
  apply WHP.success (anchor_whp hu)
  filter_upwards [hM,hd] with n hn hd H hH
  have hcov (X) (hx : X ∈ layer m H) :=
    cover_full (hH.2 X (mem_filter.mp hx).2) n
  have ht : tail n H = ∅ := by
    apply eq_empty_of_forall_notMem
    intro Y hy
    have hY : Y.card ≤ n := by simpa using card_le_univ Y
    exact hY.not_gt (mem_filter.mp hy).2
  have hb : n.choose m*1 ≤ M n := by simpa using hn
  apply mem_filter.mpr
  refine ⟨mem_univ _,((all_anchors hH.1 le_rfl hcov).more hb).represents ?_⟩
  rw [ht,card_empty,Nat.cast_zero]
  positivity

theorem integer_upper (m : ℕ) (b : ℝ) (hM : ∀ᶠ n : ℕ in atTop, n.choose m ≤ M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n) :
    Upper 2 M err (coefficient m (m*Real.log 2) b) := by
  rw [coeff_eq,sub_self,zero_div,mul_zero,Real.exp_zero,mul_one]
  exact whole m hM hd

theorem law (hm : m*Real.log 2 ≤ α) (hm' : α < ((m+1:ℕ):ℝ)*Real.log 2)
    (hb : 1 < b) (hb' : b ≤ 2)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hfull : m*Real.log 2 = α → ∀ᶠ n : ℕ in atTop, n.choose m ≤ M n)
    (hd : ∀ᶠ n in atTop, 0 ≤ err n)
    (hs : AtMost 2 b err) (hl : b = 2 ∨ AtLeast 2 b err)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    Sharp 2 M err (coefficient m α b) := by
  have ha := (mul_nonneg (Nat.cast_nonneg _) Links.log2_pos.le).trans hm
  refine ⟨Links.lower ha hm' hb hb' hs rate,?_⟩
  rcases hm.eq_or_lt with h|h
  · rw [← h]
    exact integer_upper m b (hfull h) hd
  exact upper h hb.le hM (fun _ hg => tail_ok (le_refl 2) hb.le hg hd
    (by rw [boundary_two];exact hl)) rate

theorem exact_graph (hm : m*Real.log 2 ≤ α) (hm' : α < ((m+1:ℕ):ℝ)*Real.log 2)
    (hM : ∀ᶠ n in atTop, 0 < M n)
    (hfull : m*Real.log 2 = α → ∀ᶠ n : ℕ in atTop, n.choose m ≤ M n)
    (rate : Tendsto (fun n : ℕ => Real.log (M n) / scale 2 n) atTop (𝓝 α)) :
    Sharp 2 M (fun _ => 0) (coefficient m α 2) :=
  law hm hm' (by norm_num) le_rfl hM hfull (Eventually.of_forall fun _ => le_rfl)
    (fun _ _ => Eventually.of_forall fun _ => (Real.exp_pos _).le) (Or.inl rfl) rate

end
end Typical.Tables
