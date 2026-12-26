import SplitQuarterInteger

/-!
# The first quarter for families without a unit difference
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T : ℝ}
variable {m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j k l o : I}

theorem Family.level_row (_h : Family W w f T) (prior : QuarterPrior W w f T J)
    (hm : 2 ≤ m) (hp : RowAt f J P)
    (hu : left W w f T P ≤ (m:ℝ)-1) :
    (P.card:ℝ) ≤ (2:ℝ)^m * (11/16)/2 := by
  have hh : 1 ≤ m := by omega
  have he := prior.int P hp.sub (m-1) (by omega)
    (by rw [Nat.cast_sub hh];push_cast;linarith)
  rw [show (2:ℝ)^m = 2^(m-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hh]]
  linarith

theorem Family.quarter_inner (h : Family W w f T) (p : Match f J P Q)
    (hy : extra W w f J P ≤ extra W w f J Q)
    (prior : QuarterPrior W w f T J)
    (hm : 3 ≤ m) (hu : left W w f T J ≤ m+1/4)
    (hx : extra W w f J P = 5/4) : (J.card:ℝ) ≤ (2:ℝ)^m * (3/4) := by
  have hh := left_drop (T:=T) p.second hy
  have ha := h.level_row prior (m:=m) (by omega) p.first
    (by linarith [left_drop (T:=T) (w:=w) (W:=W) p.first le_rfl])
  by_cases he : J ⊆ P ∪ Q
  · have hb := h.level_row prior (m:=m) (by omega) p.second (by linarith)
    have ht := card_union_of_disjoint p.apart
    rw [Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) he] at ht
    rw [ht,Nat.cast_add]
    linarith [show (0:ℝ) ≤ (2:ℝ)^m by positivity]
  obtain ⟨i,hi,hi'⟩ := not_subset.mp he
  obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr hi')
  have hb := h.loss p hi hip hiq (show 0 ≤ (2:ℝ)^m * (11/16)/4 by positivity) (by
    intro R hr
    have ht := prior.int R (ssubset_trans hr.sub p.second.sub) (m-2)
      (by omega) (by
        rw [Nat.cast_sub (by omega : 2 ≤ m)]
        push_cast
        linarith [h.price_drop hr])
    rw [show (2:ℝ)^m = 2^(m-2)*2^2 by rw [←pow_add,Nat.sub_add_cancel (by omega)]]
    linarith)
  have ht := h.sides p
  rw [hx] at hb ht
  linarith [show (0:ℝ) ≤ (2:ℝ)^m by positivity]

theorem Family.quarter_low (h : Family W w f T) (g : OnGrid w 4)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W)
    (prior : QuarterPrior W w f T J) (hm : 2 ≤ m) :
    Level W w f T J m (1/4) (3/4) := by
  intro hu
  by_cases he : m = 2
  · subst m
    norm_num at hu ⊢
    exact_mod_cast h.quarter_four g hs (by linarith) hf
  have hm' : 3 ≤ m := by omega
  have h₂ : 1 ≤ m := by omega
  have hp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h₂
  rw [pow_one] at hp
  by_cases hc : 1 < J.card
  case neg =>
    have ht : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
    linarith
  obtain ⟨P,Q,p,hy⟩ := h.oriented hc
  obtain h₀|h₁|h₃|h₄|h₅|h₆ :
      extra W w f J P = 1 ∨ extra W w f J P = 5/4 ∨ extra W w f J P = 3/2 ∨
      extra W w f J P = 7/4 ∨ extra W w f J P = 2 ∨ 9/4 ≤ extra W w f J P :=
    g.quarter_cases _ (h.gain p.first)
  · have hl := h.level_sum p h₀.le hy hu (A:=(2:ℝ)^(m-1)*(3/4))
      (s:=(m:ℝ)-1+1/4) (by linarith) (by
        exact fun _ hr hR => prior.low _ hr.sub _ (by omega)
          (by rw [Nat.cast_sub h₂];push_cast;linarith))
    rw [show (2:ℝ)^m = 2^(m-1)*2 by rw [←pow_succ,Nat.sub_add_cancel h₂]]
    linarith
  · exact h.quarter_inner p hy prior hm' hu h₁
  · linarith [h.level_high p (x:=2) (by linarith) hy prior hu (m:=m) (by linarith)]
  · linarith [h.level_high p (x:=2) (by linarith) hy prior hu (m:=m) (by linarith)]
  · linarith [h.level_high p h₅.le hy prior hu (m:=m) (by linarith)]
  linarith [h.level_far p hy prior hm' (by norm_num) hu (by linarith)]

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
