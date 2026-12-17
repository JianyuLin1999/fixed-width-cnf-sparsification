import DenseChoices

/-!
# Every large set has a positive fraction of all available k-sets
-/
namespace Flagship.Containers.Routing.Cross.Dense
open Finset Function Fragments Shadow
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A : Graph V} {S W E F U Z : Finset V} {u v : V}
variable {k m i l r t n d : ℕ} {q p a b : ℝ}


def large (W : Finset V) := W.powerset.filter (fun S => W.card ≤ 2*S.card)

def space (k t n : ℕ) := 4*k ≤ n ∧ 2 * divisor k * t * k^2 ≤ n

theorem small_bad (hk : 2 ≤ k) (hs : space k t n)
    (hm : m ≤ t*n) (hl : l ≤ n) :
    2 * divisor k * (m * (k^2 * l^(k-2))) ≤ n^k := by
  calc
    _ ≤ 2 * divisor k * ((t*n) * (k^2 * n^(k-2))) := by gcongr
    _ = 2 * divisor k * t * k^2 * n * n^(k-2) := by ring
    _ ≤ n * n * n^(k-2) := by have := hs.2; gcongr
    _ = n^k := by rw [←sq,←pow_add,Nat.add_sub_of_le hk]

theorem enough (hk : 2 ≤ k) (hs : space k t W.card)
    (hm : H.card ≤ t*W.card) (hc : ∀ E ∈ H, E.card = k) (hS : S ∈ large W) :
    W.card^k ≤ 2 * divisor k * (usable H k S).card := by
  obtain ⟨hw,h⟩ := mem_filter.mp hS
  have h1 := (half_sets h hs.1).trans (Nat.mul_le_mul_left _ (excluded hc S))
  have h2 := small_bad hk hs hm (card_le_card (mem_powerset.mp hw))
  rw [mul_add] at h1
  rw [mul_assoc] at h2 ⊢
  omega

theorem plenty (hk : 2 ≤ k) (hs : space k t W.card)
    (hm : H.card ≤ t*W.card) (hc : ∀ E ∈ H, E.card = k) :
    (usable H k W).Nonempty := by
  have h0 := enough hk hs hm hc (show W ∈ large W from
    mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by omega⟩)
  have he := hs.1
  have hw : 0 < W.card := by omega
  have hx := (by positivity : 0 < W.card^k)
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at h0
  omega

end
end Flagship.Containers.Routing.Cross.Dense
