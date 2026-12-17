import PriceMaximum

/-!
# The variational formula for every continuous increasing occurrence cost
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {f : Meter} {φ : ℝ → ℝ}

theorem aggregate_limit (hf : Admissible f) (hφ : Tariff φ)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hm : IsMaxOn (profileCost φ) (Set.Icc 0 1) x) :
    Tendsto (charge f φ) (𝓝[>] 0) (𝓝 (profileCost φ x)) := by
  have hupper (a : ℝ) (ha : 0 < a) (hu : a < 1) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, Possible (Aggregate f φ ε) ε (profileCost φ x + a * φ 2 + φ a) := by
    filter_upwards [envelope_upper ha,scale_top.eventually_gt_atTop 0] with ε hr hs
    exact charge_ceiling hf hφ hm ha hu hr hs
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
      filter_upwards [hupper a ha hu,envelope_lower hb hx.2 ha hu,
        scale_top.eventually_gt_atTop 0] with ε hub hlo hs
      exact hza.trans_le (bracket hub (fun _ h => charge_floor hf hφ hs hb hu hlo h)).1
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

theorem variational (hf : Admissible f) (hφ : Tariff φ) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, (∀ y ∈ Set.Icc (0:ℝ) 1, (1-y)*φ y ≤ (1-x)*φ x) ∧
       Tendsto (charge f φ) (𝓝[>] 0) (𝓝 ((1-x)*φ x)) := by
  have hc : Continuous (profileCost φ) := by
    have := hφ.cont
    unfold profileCost
    fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,zero_le_one⟩ hc.continuousOn
  exact ⟨x,hx,fun _ hy => hm hy,aggregate_limit hf hφ hx hm⟩

end
end Flagship.Binary.Paper
