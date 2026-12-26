import ClockInsert

/-!
# Nonuniform exposure of a forced set and a decreasing event
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
open Erasure (IdealOn Inside)

open Erasure (pinned Decreases)

variable [DecidableEq V]

def red (W : Finset V) (p a : V → ℝ) (f : Finset V → ℝ) :=
  margin W (remProb p a) f

theorem Density.red (hf : Density W p f) (ha : 0 ≺ a) (ha' : a ≺ p) :
    Density W a (Vertex.red W p a f) :=
  hf.margin ha (ha'.trans hf.small) (rem_pos ha' hf.small) (rem_lt ha' hf.small)
    (rem_add (ha'.trans hf.small) _)

theorem av_red (hp : 0 ≺ p) (ha : a ≺ 1) (f h : Finset V → ℝ) (W : Finset V) :
    ex W a (red W p a f) h = ex W p f (fun X => avg X (a/p) h) :=
  margin_ex (rem_add ha _) (funext fun i => mul_div_cancel₀ (a i) (show 0 < p i from hp i).ne') W f h

theorem red_pin (hs : S ⊆ W) (p : V → ℝ) (f h : Finset V → ℝ) :
    ex W a (red W p a f) (pinned S h) =
      (∏ i ∈ S, a i) * ex W a (red W p a (fun X => f (S ∪ X))) (fun X => h (S ∪ X)) := by
  have he : ∀ X, red W p a f X * pinned S h X =
      if S ⊆ X then red W p a f X * h X else 0 := by
    intro X; unfold pinned; split <;> simp
  unfold ex
  rw [avg_congr (fun X _ => he X) a,avg_pin hs]
  simp only [red,margin,union_assoc]

def shrunk (a : V → ℝ) := reduced * a

omit [DecidableEq V] in
theorem shrunk_pos (ha : 0 ≺ a) : 0 ≺ shrunk a :=
  fun i => Erasure.shrunk_pos (ha i)

omit [DecidableEq V] in
theorem shrunk_lt (ha : 0 ≺ a) : shrunk a ≺ a :=
  fun i => Erasure.shrunk_lt (ha i)

theorem Chosen.move (ht : Chosen W P p K f) (ha : 0 ≺ a) (ha' : a ≺ p)
    (hs : S ∈ K) (hh : Decreases W h) :
    ((1:ℝ)/16)^(4*S.card) * ex W a (red W p a f) h ≤
      ex W (shrunk a) (red W p (shrunk a) (fun X => f (S ∪ X))) h := by
  have hp := ht.prob.pos
  have hb := ha'.trans ht.prob.small
  have ha₀ : 0 ≤ a/p := fun i => div_nonneg (ha.le i) (hp.le i)
  have ha₁ : a/p ≤ 1 := fun i => div_le_one_of_le₀ (ha'.le i) (hp.le i)
  have he := ht.shift hs (decreasing_avg hh ha₀ ha₁)
  simp only [avg_repeat] at he
  rw [av_red hp hb,av_red hp ((shrunk_lt ha).trans hb)]
  have hq : shrunk a / p = reduced*(a/p) :=
    funext fun i => mul_div_assoc (reduced i) (a i) (p i)
  rwa [hq]

theorem Chosen.drop (ht : Chosen W P p K f) (ha : 0 ≺ a) (ha' : a ≺ p)
    (hr : R ⊆ W) (hh : Decreases W h) :
    ex W a (red W p a f) (pinned R h) ≤ (∏ i ∈ R, a i) * ex W a (red W p a f) h := by
  rw [red_pin hr]
  refine mul_le_mul_of_nonneg_left ?_ (prod_pos fun i _ => (show 0 < a i from ha i)).le
  apply avg_le ha.le (ha'.trans ht.prob.small).le
  intro X hx
  have hn : red W p a (fun X => f (R ∪ X)) X ≤ red W p a f X :=
    avg_le (rem_pos ha' ht.prob.small).le (rem_lt ha' ht.prob.small).le
      (fun _ hy => ht.union_le hr (union_subset hx hy))
  exact mul_le_mul hn (hh.2 X (R ∪ X) subset_union_right (union_subset hr hx))
    (hh.1 _ (union_subset hr hx)) ((ht.prob.red ha ha').nn X hx)

theorem Chosen.pin_transport (ht : Chosen W P p K f) (ha : 0 ≺ a) (ha' : a ≺ p)
    (hr : R ⊆ W) (hs : S ∈ K) (hh : Decreases W h)
    (he : ∀ X, h (S ∪ X) = h X) :
    (∏ i ∈ S, a i/2^(23:ℕ)) * ex W a (red W p a f) (pinned R h) ≤
      (∏ i ∈ R, a i) * ex W (shrunk a) (red W p (shrunk a) f) (pinned S h) := by
  have hs' := ht.ideal.ground hs
  have hn : 0 ≤ ex W a (red W p a f) (pinned R h) := by
    apply (ht.prob.red ha ha').lower
    intro X hx _
    unfold pinned; split <;> [exact hh.1 _ hx; exact le_rfl]
  have hc : (∏ i ∈ S, a i/2^(23:ℕ)) ≤ (∏ i ∈ S, shrunk a i) * (1/16:ℝ)^(4*S.card) := by
    rw [pow_mul,←prod_const (s:=S),←prod_mul_distrib]
    exact prod_le_prod (fun i _ => div_nonneg (ha.le i) (by norm_num))
      (fun i _ => Erasure.shrunk_lower (ha.le i))
  have hu := mul_le_mul_of_nonneg_right hc hn
  rw [red_pin hs',show (fun X => h (S ∪ X)) = h from funext he]
  refine hu.trans ?_
  have hv := ht.drop ha ha' hr hh
  have hl := ht.move ha ha' hs hh
  have hp : 0 < ∏ i ∈ S, shrunk a i := prod_pos fun i _ => shrunk_pos ha i
  calc
    _ ≤ (∏ i ∈ S, shrunk a i) * ((1/16:ℝ)^(4*S.card)) *
        ((∏ i ∈ R, a i) * ex W a (red W p a f) h) := mul_le_mul_of_nonneg_left hv (mul_nonneg hp.le (by positivity))
    _ = (∏ i ∈ R, a i) * ((∏ i ∈ S, shrunk a i) * ((1/16:ℝ)^(4*S.card) *
        ex W a (red W p a f) h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hp.le) (prod_pos fun i _ => (show 0 < a i from ha i)).le

end
end Flagship.Containers.Routing.Vertex
