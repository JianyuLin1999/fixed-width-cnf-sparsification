import TraceSpare
import TraceRareParts

/-!
# Capacity of classes inside a restriction of price below three
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {A W U X Y S F E D B Z : Finset V} {v₀ u₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

variable {H G : Graph V}
open Dyad Dyad.Exact Dyad.Exact.Edit

/-- Whole classes with purchase overlap below one, including the reference. -/
def lowParts (W : Finset V) (w : V → ℝ) (f : I → Finset V)
    (J : Finset I) (i : I) (P : Finset I) :=
  (traceParts W f J i).filter fun Q => mass w (purchase W f i P ∩ purchase W f i Q) < 1

theorem lowParts_count (ho : ∀ i, Pure H W w T (f i)) (hi : i ∈ J)
    (P : Finset I) :
    (∑ Q ∈ lowParts W w f J i P, Q.card) = (smallOverlap W w f J i P).card := by
  let g := fun k => if mass w (purchase W f i P ∩ (f k \ f i)) < 1 then (1:ℕ) else 0
  rw [smallOverlap,card_filter,←traceParts_sum_fiberwise W f J i g,lowParts,sum_filter]
  refine sum_congr rfl fun Q hq => ?_
  let d := mass w (purchase W f i P ∩ purchase W f i Q) < 1
  have he : (∑ k ∈ Q, g k) = ∑ _k ∈ Q, if d then 1 else 0 := by
    refine sum_congr rfl fun k hk => ?_
    simp only [g,d,purchase_eq ho hi hq hk]
  rw [he]
  by_cases hd : d <;> simp [hd, show (mass w (purchase W f i P ∩ purchase W f i Q) < 1) = d from rfl]

theorem Family.four_count (a : Family W w f T) (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hn : P.Nonempty) (ht : left W w f T P ≤ 4) :
    P.card ≤ 2^⌊left W w f T P⌋₊ := by
  have h := a.count_restriction hw hr hc ho P
  rwa [graph_floor (a.remaining hn) ht] at h

theorem Family.window_full (a : Family W w f T) (hw : ∀ v, 0 < w v) (hr : ranked H W 2) (hc : Costly H w T)
    (ho : ∀ i, Pure H W w T (f i))
    (hp : P ∈ traceParts W f J i) (hi : i ∈ R₀) (hs : P ⊆ R₀)
    (ht : left W w f T R₀ < 3) :
    P.card = 2^⌊left W w f T P⌋₊ := by
  have hn := (traceParts_info hp).1
  by_cases hb : 1 < P.card
  · have hz : left W w f T P < 2 := by linarith only [a.rare_inside ho hp hb hi hs,ht]
    have h := a.four_count hw hr hc ho hn (by linarith only [hz])
    have hk : ⌊left W w f T P⌋₊ < 2 :=
      (Nat.floor_lt (a.remaining hn)).mpr (by push_cast; exact hz)
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show ⌊left W w f T P⌋₊ ≤ 1 by omega)
    omega
  have h : P.card = 1 := le_antisymm (not_lt.mp hb) (card_pos.mpr hn)
  rw [h,rare_single_price ho h]
  norm_num

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
