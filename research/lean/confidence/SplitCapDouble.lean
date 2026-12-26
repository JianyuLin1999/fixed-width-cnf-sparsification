import SplitCapBound
import SpectrumProduct

/-!
# Exact doubling above the uniform cutoff

A restriction saving n positive units can buy back n−1 independent
edges at the preceding price. Thus a strict improvement on doubling
would give a failure at the original level, with all its labels.
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {f : I → Finset V}
variable {T t s : ℝ} {m n r : ℕ} {J P : Finset I}

/-- After removing the common core of P, use n independent edges
in the spare budget. -/
theorem Family.pack_restriction (a : Family W w f T) (hw : ∀ v, 0 < w v)
    (hr : ranked H W r) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hr' : 1 ≤ r) (hp : P.Nonempty) (ht : (n:ℝ) + left W w f T P ≤ t) :
    r^n * P.card ≤ index r t := by
  have h₀ := a.remaining hp
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  exact (Nat.mul_le_mul (powers hr' (le_refl (n:ℝ)))
    (a.count_restriction hw hr hc ho P)).trans
    ((Spectrum.product hr' hn h₀).trans (index_mono hr' (add_nonneg hn h₀) ht))

theorem Family.above_double (a : Family W w f T) (hw : ∀ v, 0 < w v)
    (hr : ranked H W 2) (hc : Costly H w T) (ho : ∀ i, Pure H W w T (f i))
    (hm : (m:ℝ) ≤ t) (ht : T ≤ t+1) (hu : T < (m:ℝ)+1+1)
    (hj : 2 * index 2 t < J.card) : Failure W w f T J (m+1) := by
  have h₀ : 0 ≤ mass w (core W f J) := sum_nonneg fun v _ => a.pos v
  have hl : left W w f T J ≤ T := sub_le_self _ h₀
  refine ⟨a,?_,?_,?_⟩
  · rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (powers (by decide) hm)).trans_lt hj
  · rw [Nat.cast_succ]
    exact hl.trans_lt hu
  intro n hn P _ hp hd
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ] at hd
  have he : (d:ℝ) + left W w f T P ≤ t := by linarith only [ht,hl,hd]
  rw [pow_succ',mul_assoc]
  exact (Nat.mul_le_mul_left _ (a.pack_restriction hw hr hc ho (by decide) hp he)).trans_lt hj

theorem graph_double (hm : 137 ≤ m) (h₀ : 0 ≤ s) (hs : s < 1) :
    index 2 ((m:ℝ)+1+s) = 2 * index 2 ((m:ℝ)+s) := by
  have ht : 0 ≤ (m:ℝ)+s := add_nonneg (Nat.cast_nonneg _) h₀
  have he : (m:ℝ)+1+s = 1+(m+s) := by ring
  refine le_antisymm ?_ ?_
  · by_contra! hj
    have hu : 0 ≤ (m:ℝ)+1+s := he.symm ▸ add_nonneg zero_le_one ht
    obtain ⟨W,H,w,f,hw,hr,hc,hi,ho⟩ := one_system (realize (r:=2) (by decide) hu)
    have ha := (of_optima hw hr hc hi ho).above_double hw hr hc ho
      (show (m:ℝ) ≤ m+s by linarith) (by linarith) (by linarith)
      (J:=univ) (by simpa using hj)
    have hb := ha.cutoff
    omega
  rw [he]
  exact (Nat.mul_le_mul_right _ (Spectrum.unit (by decide : 1 ≤ 2))).trans
    (Spectrum.product (by decide) zero_le_one ht)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
