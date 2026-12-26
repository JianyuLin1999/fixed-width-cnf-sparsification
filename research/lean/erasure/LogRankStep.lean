import LogRankSection

/-!
# A single halving step with no dependence on the total price
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

variable [DecidableEq V]

theorem short_bill (ht : Chosen W P p K f) (hu : Span P p q (n+1))
    (hg : Frontier W K G (2*k)) (hc : Covers G H) (hx : Heavy q x H)
    (hq : 0 < q) (ih : Bound W P q n k) :
    P * (x - ex W (draw q) (red W p (draw q) f) (fun X => bill q (big G (2*k) X))) ≤
      q * allowance k * action W P p K f := by
  obtain ⟨_,hs,hb,hl⟩ := hu.step ht.times hq
  let b := remProb p (draw q)
  have ha := hs.margin ht.prob
  let D := fun X => action W P b (afterSet K X) (blue W b f X)
  have he := ha.le
    (g:=fun X => P * (x-bill q (big G (2*k) X)))
    (h:=fun X => q*allowance k*D X)
    (fun X hX hm =>
      ih (hs.after ht.toTrial hb hX hm) hl (next_rank hg.rank X)
        (next_safe hg ht.ideal X) (next_price hc
          (hg.safe ht.ideal (hs.inside ht.toTrial X hX hm)) hx hq))
  rw [ex_scale,ex_minus,ha.const,ex_scale] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hs.carry ht.toTrial)
    (mul_pos hq (allowance_pos k)).le)

theorem halving (hk : 0 < k) (hq : 0 < q) (ih : Bound W P q n k) :
    Bound W P q (n+1) (2*k) := by
  intro K p f H x ht hu hr hh hx
  obtain ⟨L,g,hl,hg,hc⟩ := select_trial ht
  have hs : ∀ X ∈ L, Legal H X := fun _ hm => hh _ (hl hm)
  have hy := inner_frontier hg.ideal hr
  have he := short_bill hg hu hy (inner_cover hg.ideal hr hs) hx hq ih
  have hf := long_bill hg hy hq hk (hu.step ht.times hq).1
  have hd := mul_le_mul_of_nonneg_left (allowance_step hk) (mul_nonneg hq.le hg.toTrial.nn)
  have hj := mul_le_mul_of_nonneg_left hc (mul_pos hq (allowance_pos (2*k))).le
  rw [div_eq_mul_one_div] at hf
  linarith only [he,hf,hd,hj]

theorem rank_power (W : Finset V) (P : ℝ) (hq : 0 < q) (n : ℕ) :
    Bound W P q n (2^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro K p f H x ht _ hr hh hx
    exact initial_bound ht hr hh hq hx
  | succ n ih =>
    rw [pow_succ']
    exact halving (by positivity) hq ih

end
end Flagship.Containers.Routing.Erasure
