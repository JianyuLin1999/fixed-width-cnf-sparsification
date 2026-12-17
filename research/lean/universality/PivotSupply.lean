import PivotCouple

/-!
# Supply of tileable complements from the two external inputs
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}


theorem small_fraction (hx : 0 < x) (hΔ : 2 ≤ Δ) :
    ∃ a, 0 < a ∧ a ≤ (1/2:ℝ) ∧ 2*a*Δ*(1+x) ≤ x/2 := by
  let v := 4*(Δ:ℝ)*(1+x)
  have hv : 0 < v := by unfold v;positivity
  refine ⟨min (1/2) (x/v),by positivity,min_le_left ..,?_⟩
  have h := (le_div_iff₀ hv).mp (min_le_right ((1:ℝ)/2) (x/v))
  unfold v at *
  linarith

theorem stock_limit (hΔ : 2 ≤ Δ) (he : 0 < ε)
    (hc : CouplingInput (Δ+1)) (hk : MatchingInput (Δ+1)) :
    SupplyAt (Δ+1) (fun n => firstRate n Δ ε) := by
  obtain ⟨δ,y,hδ,hy,ho⟩ := hc
  have ht := couple_rates hΔ he hy hδ
  obtain ⟨e,he',h'⟩ := ho (fun n => firstRate n Δ ε) (fun n => logMargin n Δ (ε/4)) ht
  have hx : 0 < ε/4 := by positivity
  obtain ⟨a,ha,ha',hu⟩ := small_fraction hx hΔ
  obtain ⟨z,hz,h⟩ := matching_grid hk ha ha' hx hu
  refine ⟨a,ha,ha',fun b => ?_⟩
  have h₀ := (risk_vanish hz b).add he'
  rw [zero_add] at h₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀ ?_ ?_
  · filter_upwards [ht] with n hh
    change 0 ≤ stockFailure _ _ _ _ _
    unfold stockFailure
    conv_lhs => rw [←coin_fixed (pairs n) (firstRate n Δ ε) 0]
    exact coin_mono hh.1 hh.2.1 fun _ _ => mark_nonneg _
  filter_upwards [ht,h b,h'] with n hh hm hg
  obtain ⟨_,_,_,hπ,hπ',_⟩ := hh
  exact (hg (fun G => stocked G (Δ+1) b a) (fun _ _ => stocked_mono)).trans
    (add_le_add (hm hπ hπ') le_rfl)

/-- Upper half of the sharp threshold, with the external literature
inputs separated from the finite and limiting reductions. -/
theorem sharp_upper (hΔ : 2 ≤ Δ) (he : 0 < ε)
    (hprep : Preparatory Δ) (hc : CouplingInput (Δ+1)) (hk : MatchingInput (Δ+1))
    (p : ℕ → ℝ) (hp : ∀ᶠ n in atTop, (1+ε)*critical n Δ ≤ p n ∧ p n ≤ 1) :
    Tendsto (fun n => degreeSuccess n Δ (p n)) atTop (𝓝 1) := by
  apply from_supply hΔ hprep p (fun n => firstRate n Δ ε) (stock_limit hΔ he hc hk)
  filter_upwards [hp,spare_rate hΔ he,eventually_gt_atTop (0:ℕ)] with n hh hs hn
  exact ⟨mul_nonneg (by positivity) (crit_nn hn _),hs.trans hh.1,hh.2⟩

end
end Flagship.Containers.Routing.Universality.Pivot
