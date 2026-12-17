import ConfidenceWide

/-!
# Price caps that may grow with the time horizon
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

theorem capped (hw : ∀ v, 0 < w v) (hm : 1 ≤ M)
    (hu : 0 ≤ u) (ht : u ≤ t) (h : ℕ) :
    Valid W w (2^h) M (excess h M t*M) u := by
  have ht' := hu.trans ht
  have hs := scale_lower hm ht'
  induction h generalizing u with
  | zero =>
    exact below hw hm hu ht (by norm_num) (by push_cast;linarith) 0
  | succ h ih =>
    rcases le_total ((2^(h+1):ℕ):ℝ) (4*scale M t) with hl|hl
    · exact below hw hm hu ht (Nat.one_le_pow _ _ (by decide)) hl _
    have ha : 8*M ≤ excess (h+1) M t*M :=
      mul_le_mul_of_nonneg_right (by linarith [initial hm ht' (h+1)]) (by linarith)
    have he : excess (h+1) M t*M-excess h M t*M=9*M := by
      unfold excess
      push_cast
      ring
    have hd : 2^(h+1) = 2^h+(2^h:ℕ) := by rw [pow_succ,mul_two]
    obtain ⟨n,hn⟩ := exists_nat_ge u
    induction n generalizing u with
    | zero =>
      apply trivial hw hu
      exact (mul_le_mul_of_nonneg_right (show u ≤ 8 by norm_num at hn;linarith)
        (show 0 ≤ M by linarith)).trans ha
    | succ n hi =>
      rcases le_total u 8 with h₀|h₀
      · exact trivial hw hu ((mul_le_mul_of_nonneg_right h₀ (by linarith)).trans ha)
      push_cast at hn
      have hu₁ : 0 ≤ u-8 := by linarith
      have hu₂ : u-8 ≤ t := by linarith
      exact step hw (by norm_num : (1:ℝ) ≤ 8) h₀ (hi hu₁ hu₂ (by linarith))
        (ih hu₁ hu₂) (wide_tax hm hu ht hd hl he)

end
end Flagship.Containers.Routing.Precision
