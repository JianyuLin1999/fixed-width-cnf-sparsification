import QuadWitnessNormalize
import QuadWitnessRates

/-!
# A probability distribution of witnesses with pointwise coverage guarantees
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {i j : I} {k : ℕ}
variable {K : Finset I} {U X : Finset V} {b c : ℝ} {v₀ : V}

theorem Failure.witness_mass (a : Failure W w f T J 5)
    (ho : ∀ i, Pure H W w T (f i)) (hn : J.card = 33) (hq : RowAt f J Q)
    (hx : extra W w f J Q < 3/2) (hp : RowAt f J P) (hd : Disjoint Q P)
    (hb : 14 ≤ P.card) (_hc : P.card ≤ 15) (hk : K = J \ (P ∪ Q))
    (_hl : 3 ≤ K.card) (_hu : K.card ≤ 4) {b : ℝ}
    (hb' : (P.card = 15 ∧ K.card = 3 ∧ b = 4/9) ∨
      (P.card = 15 ∧ K.card = 4 ∧ left W w f T K < 3 ∧ b = 8/17) ∨
      (P.card = 14 ∧ K.card = 4 ∧ left W w f T K < 3 ∧ b = 3/7) ∨
      (P.card = 15 ∧ K.card = 4 ∧ b = 8/19) ∨
      (P.card = 14 ∧ K.card = 4 ∧ b = 2/7)) :
    Nonempty (Witness f J P Q K b) := by
  have hm := a.witness_p hn hq hx hp hd hb hk
  have hg := a.fam.witness_misses hq hk
  have ht : 0 < b ∧ 1/2 < mass w (allDonors W f J P Q K) ∧
      b * mass w (allDonors W f J P Q K) ≤ mass w (allDonors W f J P Q K) - 1/2 := by
    rcases hb' with ⟨he,hc,rfl⟩|⟨he,hc,hl,rfl⟩|⟨he,hc,hl,rfl⟩|⟨he,hc,rfl⟩|⟨he,hc,rfl⟩
    · rw [he] at hm
      rw [hc] at hg
      push_cast at hm hg
      exact ⟨by norm_num,by linarith only [hm,hg],by linarith only [hm,hg]⟩
    · have hl' := a.witness_low ho hq hk hc hl
      rw [he] at hm
      rw [hc] at hl'
      push_cast at hm hl'
      exact ⟨by norm_num,by linarith only [hm,hl'],by linarith only [hm,hl']⟩
    · have hl' := a.witness_low ho hq hk hc hl
      rw [he] at hm
      rw [hc] at hl'
      push_cast at hm hl'
      exact ⟨by norm_num,by linarith only [hm,hl'],by linarith only [hm,hl']⟩
    · rw [he] at hm
      rw [hc] at hg
      push_cast at hm hg
      exact ⟨by norm_num,by linarith only [hm,hg],by linarith only [hm,hg]⟩
    · rw [he] at hm
      rw [hc] at hg
      push_cast at hm hg
      exact ⟨by norm_num,by linarith only [hm,hg],by linarith only [hm,hg]⟩
  exact a.fam.witness_normalize hq hx hp hd ht.1 ht.2.1 ht.2.2

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
