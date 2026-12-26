import SplitChoice

/-!
# A bound between consecutive integral budgets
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

theorem cut_mono (h : s ≤ t) : cut s ≤ cut t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sub_le_sub h le_rfl)) (by norm_num)

theorem double_cut (t : ℝ) : 2*cut (t-1) = cut t := by
  unfold cut
  rw [show t-1-3/2 = (t-3/2)-1 by ring, Real.rpow_sub (by norm_num : (0:ℝ) < 2)
    (t-3/2) 1,Real.rpow_one]
  ring

theorem Family.envelope (h : Family W w f T) (ht : left W w f T J < m+1) :
    (J.card : ℝ) ≤ max ((2:ℝ)^m) (cut (left W w f T J)) := by
  induction J using Finset.strongInductionOn generalizing m with
  | _ J ih =>
    by_cases hn : 1 < J.card
    · rcases h.alternative hn with ⟨P,Q,hp,hq,hd,he⟩|h₁
      · cases m with
        | zero =>
          norm_num at ht
          linarith [h.price_drop hp,h.remaining hp.ne]
        | succ m =>
          push_cast at ht
          have aux (R : Finset I) (hr : RowAt f J R) : (R.card : ℝ) ≤
              max ((2:ℝ)^m) (cut (left W w f T J - 1)) := by
            have hh := h.price_drop hr
            exact (ih R hr.sub (m:=m) (by linarith)).trans
              (max_le_max le_rfl (cut_mono hh))
          have he' := card_union_of_disjoint hd
          rw [he] at he'
          rw [he',Nat.cast_add,pow_succ]
          have h₂ := add_le_add (aux _ hp) (aux _ hq)
          rcases le_total (cut (left W w f T J - 1)) ((2:ℝ)^m) with hm|hm
          · rw [max_eq_left hm] at h₂
            exact le_max_of_le_left (by linarith)
          rw [max_eq_right hm] at h₂
          exact le_max_of_le_right (by linarith [double_cut (left W w f T J)])
      exact le_max_of_le_right h₁
    refine le_max_of_le_left (le_trans (b:=1) ?_ (one_le_pow₀ (by norm_num)))
    exact_mod_cast le_of_not_gt hn

theorem Family.absolute (h : Family W w f T) (ht : T < m+1) (J : Finset I) :
    (J.card : ℝ) ≤ max ((2:ℝ)^m) (cut T) := by
  have hd : left W w f T J ≤ T :=
    sub_le_self _ (sum_nonneg fun v _ => h.pos v)
  exact (h.envelope (hd.trans_lt ht)).trans (max_le_max le_rfl (cut_mono hd))

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
