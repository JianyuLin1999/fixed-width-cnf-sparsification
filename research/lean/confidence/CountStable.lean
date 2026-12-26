import CountSlope
import CountBasis
import CountJoin

/-!
# The count of simultaneous optimum covers controls the edit cost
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

open Dyad.Exact.Edit

/-- A uniform bound on every subfamily, including the edit cost off its core. -/
theorem edit_restricted (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (hinj : Injective f) (ho : ∀ i, Pure H W w T (f i)) (J : Finset I) :
    (J.card:ℝ) ≤ (2:ℝ)^(editPrice H W w f T J) := by
  have h := of_optima hw hr hc hinj ho
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hn : 1 < J.card
    case neg =>
      by_cases he : J.Nonempty
      · obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm (le_of_not_gt hn) (card_pos.mpr he))
        rw [card_singleton,Nat.cast_one]
        exact Real.one_le_rpow (by norm_num) (edit_single hw ho i)
      simp only [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
      positivity
    obtain ⟨P,Q,p,hy⟩ := h.oriented hn
    have ha := (ih P p.first.sub).trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (h.edit_step hw H p.first (le_refl (extra W w f J P))))
    by_cases he : J ⊆ P ∪ Q
    · have hu := Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he
      have hs := card_union_of_disjoint p.apart
      rw [hu] at hs
      rw [hs,Nat.cast_add]
      refine edit_pair (h.gain p.first) (h.gain p.second)
        (show 0 ≤ mass w (bloc W f J P) from sum_nonneg fun v _ => h.pos v)
        (show 0 ≤ mass w (bloc W f J Q) from sum_nonneg fun v _ => h.pos v)
        ha ((ih Q p.second.sub).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (h.edit_step hw H p.second (le_refl (extra W w f J Q)))))
        (h.edit_count hw p.symm ih) (h.edit_count hw p ih) ?_
      intro hx hy'
      have he' : J ⊆ Q ∪ P := by rwa [union_comm]
      exact ⟨(ih P p.first.sub).trans (Real.rpow_le_rpow_of_exponent_le
        (by norm_num) (p.edit_patch h hw hr hc ho he hx hy')),
        (ih Q p.second.sub).trans (Real.rpow_le_rpow_of_exponent_le
          (by norm_num) (by linarith only [p.symm.edit_patch h hw hr hc ho he' hy' hx]))⟩
    obtain ⟨i,hi,hh⟩ := not_subset.mp he
    obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hh)
    have hb := (ih Q p.second.sub).trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (h.edit_step hw H p.second hy))
    refine (h.sides p).trans (discount_strict le_rfl (by norm_num)
      (h.gain p.first) ha hb (h.loss p hi hip hiq (by positivity) ?_))
    exact fun _ hR => h.edit_trace hw p.second hy ih hR

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
