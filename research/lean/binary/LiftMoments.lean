import LiftMeters

/-!
# Continuous occurrence costs for projected covers
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ : ℝ} {γ : ℝ → ℝ}
variable {V V' : Piece n b} {full : Bool}
variable {P : Resource} {Q : Cost}
variable {both : Bool} {φ : ℝ → ℝ}

def meanCost (full both : Bool) (γ : ℝ → ℝ) (φ : ℝ → ℝ) (ε : ℝ) :=
  optimum (FeasibleAt full (aggregate both φ ε) γ) ε

theorem mean_floor (hφ : Tariff φ) (hs : 0 < scale ε)
    (hx : 0 < x) (ha : α < 1) (hr : Hard ε (γ ε) x α)
    (hc : FeasibleAt full (aggregate both φ ε) γ ε C) :
    (1-α)*(1-x)*φ ((1-α)*x) ≤ C := by
  obtain ⟨n,hn,F,G,_,hw,hb⟩ := (aggregate_fits both full hφ hs).dominates hr hc
  let H := high (G ∩ F) ((1-α)*x*scale ε)
  have hp := mul_pos (sub_pos.mpr ha) hx
  have hh := mul_le_mul_of_nonneg_right hw.2.le (hφ.nonneg hp.le)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  calc
    _ ≤ (H.card:ℝ)*φ ((1-α)*x) := by unfold H; linarith only [hh]
    _ = ∑ _i ∈ H, φ ((1-α)*x) := by simp
    _ ≤ ∑ i ∈ H, φ ((meter both n G i:ℝ)/scale ε) := by
      apply sum_le_sum
      intro i hi
      have hu := (high_mem.mp hi).le.trans (Nat.cast_le.mpr
        ((degree_mono inter_subset_left _).trans (meter_valid both n G i).1))
      exact hφ.mono hp.le (by show 0 ≤ (meter both n G i:ℝ)/scale ε;positivity)
        ((le_div_iff₀ hs).mpr hu)
    _ ≤ ∑ i, φ ((meter both n G i:ℝ)/scale ε) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hφ.nonneg (by positivity))
    _ ≤ _ := hb

theorem mean_limit (full both : Bool) (hg : Subpower γ) (hφ : Tariff φ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : IsMaxOn (profileCost φ) (Set.Icc 0 1) x) :
    Tendsto (meanCost full both γ φ) (𝓝[>] 0) (𝓝 (profileCost φ x)) := by
  have hupper (a : ℝ) (ha : 0 < a) (hu : a < 1) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, FeasibleAt full (aggregate both φ ε) γ ε (profileCost φ x + a * φ 2 + φ a) := by
    filter_upwards [envelope_upper ha,scale_top.eventually_gt_atTop 0,hg.1] with ε hr hs hγ
    exact (aggregate_fits both full hφ hs).offer hγ
      (charge_ceiling (meter_valid both) hφ hm ha hu hr hs)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    by_cases hb : 0 < x
    · have hc : Continuous (fun a : ℝ => (1-a)*(1-x)*φ ((1-a)*x)) := by
        have := hφ.cont
        fun_prop
      have hl : ∀ᶠ a : ℝ in 𝓝[>] 0, z < (1-a)*(1-x)*φ ((1-a)*x) :=
        eventually_nhdsWithin_of_eventually_nhds
          ((hc.tendsto 0).eventually_const_lt (by simpa [profileCost] using hz))
      obtain ⟨a,hza,ha,hu⟩ := (hl.and (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).exists
      filter_upwards [hupper a ha hu,profile hg hb hx.2 ha hu,
        scale_top.eventually_gt_atTop 0] with ε hub hlo hs
      exact hza.trans_le (bracket hub (fun _ h => mean_floor hφ hs hb hu hlo h)).1
    have he : x = 0 := le_antisymm (not_lt.mp hb) hx.1
    have hz' : z < 0 := by simpa [he,profileCost,hφ.zero] using hz
    filter_upwards [hupper (1/2) (by norm_num) (by norm_num)] with ε hub
    exact hz'.trans_le (bracket hub (fun _ h => h.1)).1
  intro z hz
  have hc : Continuous (fun a : ℝ => profileCost φ x + a * φ 2 + φ a) := by
    have := hφ.cont
    fun_prop
  have hl : ∀ᶠ a : ℝ in 𝓝[>] 0, profileCost φ x + a * φ 2 + φ a < z :=
    eventually_nhdsWithin_of_eventually_nhds
      ((hc.tendsto 0).eventually_lt_const (by simpa [hφ.zero] using hz))
  obtain ⟨a,hza,ha,hu⟩ := (hl.and (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))).exists
  filter_upwards [hupper a ha hu] with ε hub
  exact (bracket hub (fun _ h => h.1)).2.trans_lt hza

theorem variational (full both : Bool) (hg : Subpower γ) (hφ : Tariff φ) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, (∀ y ∈ Set.Icc (0:ℝ) 1, (1-y)*φ y ≤ (1-x)*φ x) ∧
       Tendsto (meanCost full both γ φ) (𝓝[>] 0) (𝓝 ((1-x)*φ x)) := by
  have hc : Continuous (profileCost φ) := by
    have := hφ.cont
    unfold profileCost
    fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,zero_le_one⟩ hc.continuousOn
  exact ⟨x,hx,fun _ hy => hm hy,mean_limit full both hg hφ hx hm⟩

theorem moments (full both : Bool) (hg : Subpower γ) (hp : 0 < p) :
    Tendsto (meanCost full both γ (fun z : ℝ => z ^ p)) (𝓝[>] 0)
      (𝓝 (1/(1+p) * (p/(1+p))^p)) := by
  have hx : p/(1+p) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hm : IsMaxOn (profileCost (fun z : ℝ => z ^ p)) (Set.Icc 0 1) (p/(1+p)) :=
    fun _ hy => power_bound hp hy
  have h := mean_limit full both hg (power_tariff hp) hx hm
  unfold profileCost at h
  rw [show 1-p/(1+p) = 1/(1+p) by field_simp;ring] at h
  exact h

end
end Flagship.Binary.Lift
