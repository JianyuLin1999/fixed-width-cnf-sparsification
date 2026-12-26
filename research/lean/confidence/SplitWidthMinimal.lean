import SplitWidthFailure

/-!
# Reduction to a first failing level for arbitrary nonnegative real weights
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ} {v₀ : V}
variable {f : I → Finset V} {P Q R J : Finset I} {i j k l o : I}

theorem Family.focus (h : Family W w f T)
    (ht : left W w f T J < (m:ℝ)+1) (hc : 2^m < J.card) :
    ∃ n ≤ m, ∃ R ⊆ J, Failure W w f T R n ∧
      left W w f T R - n ≤ left W w f T J - m := by
  induction m using Nat.strong_induction_on generalizing J with
  | h m ih =>
    by_cases h₁ : ∀ n : ℕ, 0 < n → ∀ P ⊆ J, P.Nonempty →
        left W w f T P ≤ left W w f T J - (n:ℝ) → 2^n * P.card < J.card
    · exact ⟨m,le_rfl,J,Subset.rfl,⟨h,hc,ht,fun {n} hn {P} => h₁ n hn P⟩,le_rfl⟩
    push Not at h₁
    obtain ⟨n,hn,P,hP,hne,hz,hk⟩ := h₁
    have hm : n ≤ m := by
      have hw : (n:ℝ) < m + 1 := by linarith only [ht,hz,h.remaining hne]
      exact Nat.le_of_lt_succ (by exact_mod_cast hw)
    have hd : 2^(m-n) < P.card := by
      by_contra! he
      have he' := hk.trans (Nat.mul_le_mul_left (2^n) he)
      rw [←pow_add,Nat.add_sub_of_le hm] at he'
      exact hc.not_ge he'
    have he : left W w f T P < ((m-n:ℕ):ℝ)+1 := by
      rw [Nat.cast_sub hm]
      linarith
    obtain ⟨l,hl,R,hR,hr,hu⟩ := ih (m-n) (by omega) he hd
    rw [Nat.cast_sub hm] at hu
    exact ⟨l,hl.trans (Nat.sub_le _ _),R,hR.trans hP,hr,by linarith only [hu,hz]⟩

theorem Family.extract_failure (h : Family W w f T)
    (ht : T < (m:ℝ)+1) (hc : 2^m < J.card) :
    ∃ n ≤ m, ∃ R ⊆ J, Failure W w f T R n := by
  have hn : 0 ≤ mass w (core W f J) := sum_nonneg fun v _ => h.pos v
  obtain ⟨n,hn,R,hr,ha,_⟩ := h.focus ((sub_le_self _ hn).trans_lt ht) hc
  exact ⟨n,hn,R,hr,ha⟩

theorem Failure.row_half (h : Failure W w f T J m) (hp : RowAt f J P) :
    2*(P.card:ℝ) < J.card := by
  have ht := h.prior (by decide : 0 < 1) hp.sub.1 hp.ne
    (by simpa using h.fam.price_drop hp)
  exact_mod_cast ht

theorem Failure.large_cost (h : Failure W w f T J m) (hp : RowAt f J P)
    (hP : 5*(J.card:ℝ) < 12*P.card) :
    extra W w f J P < 2 := by
  by_contra! he
  have ht := h.prior (by decide : 0 < 2) hp.sub.1 hp.ne
    (by simpa using left_drop (T:=T) hp he)
  have hh : (4:ℝ)*P.card < J.card := by exact_mod_cast ht
  linarith only [hh,hP,Nat.cast_nonneg (α:=ℝ) P.card]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
