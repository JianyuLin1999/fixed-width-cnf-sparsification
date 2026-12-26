import LogRankSchedule

/-!
# Rank reduction at an adjustable exposure rate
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

theorem rate_short (ht : Chosen W P p K f) (hu : roomLeft P p a δ (n+1))
    (hg : Frontier W K G (2*k)) (hc : Covers G H) (hx : Heavy (δ*a) x H)
    (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1) (hk : 0 < k) (ih : RateBound W P a δ n k) :
    budget P δ * (x - ex W (draw a) (red W p (draw a) f) (fun X => bill (δ*a) (big G (2*k) X))) ≤
      (δ*a) * surcharge δ k * action W P p K f := by
  obtain ⟨_,hs,hb,_⟩ := (hu.span ht.times hd').step ht.times ha
  have hq := mul_pos hd ha
  let b := remProb p (draw a)
  have hmarg := hs.margin ht.prob
  let D := fun X => action W P b (afterSet K X) (blue W b f X)
  have he := hmarg.le
    (g:=fun X => budget P δ * (x-bill (δ*a) (big G (2*k) X)))
    (h:=fun X => (δ*a)*surcharge δ k*D X)
    (fun X hX hm =>
      ih (hs.after ht.toTrial hb hX hm) (hu.next ht.times hd' ha) (next_rank hg.rank X)
        (next_safe hg ht.ideal X) (next_price hc
          (hg.safe ht.ideal (hs.inside ht.toTrial X hX hm)) hx hq))
  rw [ex_scale,ex_minus,hmarg.const,ex_scale] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hs.carry ht.toTrial)
    (mul_nonneg hq.le (surcharge_nn hd hk)))

theorem rate_double (hk : 0 < k) (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1) (ih : RateBound W P a δ n k) :
    RateBound W P a δ (n+1) (2*k) := by
  intro K p f H x ht hu hr hh hx
  obtain ⟨L,g,hl,hg,hc⟩ := select_trial ht
  have hs : ∀ X ∈ L, Legal H X := fun _ hm => hh _ (hl hm)
  have hy := inner_frontier hg.ideal hr
  have he := rate_short hg hu hy (inner_cover hg.ideal hr hs) hx ha hd hd' hk ih
  have hf := big_gain hg hy ha hk ((hu.span ht.times hd').step ht.times ha).1 hd hd'
    (budget_le ht.times.pos hd)
  have hq := mul_pos hd ha
  have hm := mul_le_mul_of_nonneg_left (surcharge_step hd hk)
    (mul_nonneg hq.le hg.toTrial.nn)
  have hj := mul_le_mul_of_nonneg_left hc (mul_nonneg hq.le (surcharge_nn hd (by omega : 0 < 2*k)))
  linarith only [he,hf,hm,hj]

theorem rate_power (W : Finset V) (P : ℝ) (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    RateBound W P a δ n (2^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro K p f H x ht hu hr hh hx
    have hq := mul_pos hd ha
    simp only [surcharge,sub_self,mul_zero,add_zero,mul_one]
    rcases le_or_gt x 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (budget_pos ht.times.pos hd').le h).trans
        (mul_nonneg hq.le ht.nn)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h.le) (base_rate ht hr hh hq hx)
    simp [roomLeft] at hu
    unfold budget
    linarith
  | succ n ih =>
    rw [pow_succ']
    exact rate_double (by positivity) ha hd hd' ih

end
end Flagship.Containers.Routing.Erasure
