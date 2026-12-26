import SplitCharge
import SplitRecount
import SplitGridIndependent

/-!
# An order bound for independent dominating sets at every threshold
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

theorem Family.living_bound (h : Family W w f T) (J : Finset I) :
    (J.card:ℝ) ≤ radix ^ mass w (living W f J) := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hn : 1 < J.card
    case neg =>
      have hh : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hn
      exact hh.trans (Real.one_le_rpow radix_one (sum_nonneg fun v _ => h.pos v))
    obtain ⟨P,Q,p,hy⟩ := h.oriented hn
    refine (h.sides p).trans (branch_cost (z:=mass w (bloc W f J Q)) (h.gain p.first)
      (sum_nonneg fun v _ => h.pos v) (Nat.cast_nonneg _) ?_ ?_ ?_)
    · exact (ih P p.first.sub).trans
        (Real.rpow_le_rpow_of_exponent_le radix_one (h.living_drop p.first))
    · exact (ih Q p.second.sub).trans
        (Real.rpow_le_rpow_of_exponent_le radix_one (by linarith [h.lost p.second]))
    apply h.recount p (Real.rpow_nonneg radix_pos.le _)
    intro R hr
    exact (ih R (ssubset_trans hr.sub p.second.sub)).trans
      (Real.rpow_le_rpow_of_exponent_le radix_one
        (by linarith [h.living_drop hr,h.living_drop p.second,h.gain hr]))

theorem Family.ground_bound (h : Family W w f T) (J : Finset I) :
    (J.card:ℝ) ≤ radix ^ mass w W :=
  (h.living_bound J).trans (Real.rpow_le_rpow_of_exponent_le radix_one
    (h.mono (filter_subset _ _)))

/-- The order bound holds independently of the complement cap. -/
theorem DominatingIndependent.order {R : V → V → Prop} {d : ℕ} {F : Finset (Finset V)}
    (h : DominatingIndependent W R k d F) (hk : 0 < k) :
    (F.card:ℝ) ≤ (179/100:ℝ)^((W.card:ℝ)/k) := by
  have hu := (h.family hk).ground_bound univ
  rw [constant_cost] at hu
  simpa [radix] using hu

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
