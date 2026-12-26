import VaryShift

/-!
# Transport after thinning and pinning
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

def red (W : Finset V) (p a : ℝ) (f : Finset V → ℝ) :=
  margin W (remProb p a) f

theorem Density.red (hf : Density W p f) (ha : 0 < a) (ha' : a < p) :
    Density W a (Erasure.red W p a f) :=
  hf.margin ha (ha'.trans hf.small) (rem_pos ha' hf.small) (rem_lt ha' hf.small)
    (rem_add (ha'.trans hf.small) _)

theorem av_red (hp : 0 < p) (ha : a < 1) (f h : Finset V → ℝ) (W : Finset V) :
    ex W a (red W p a f) h = ex W p f (fun X => avg X (a/p) h) :=
  margin_ex (rem_add ha _) (mul_div_cancel₀ _ hp.ne') W f h

def pinned (S : Finset V) (h : Finset V → ℝ) (X : Finset V) :=
  if S ⊆ X then h X else 0

theorem red_pin (ha : a < 1) (hs : S ⊆ W) (p : ℝ) (f h : Finset V → ℝ) :
    ex W a (red W p a f) (pinned S h) =
      a^S.card * ex W a (red W p a (fun X => f (S ∪ X))) (fun X => h (S ∪ X)) := by
  have he : ∀ X, red W p a f X * pinned S h X =
      if S ⊆ X then red W p a f X * h X else 0 := by
    intro X; unfold pinned; split <;> simp
  unfold ex
  rw [avg_congr (fun X _ => he X) a,avg_pin ha hs]
  simp only [red,margin,union_assoc]

def shrunk (a : ℝ) := retain eighth * a

theorem shrunk_pos (ha : 0 < a) : 0 < shrunk a := mul_pos (retain_pos e_pos) ha

theorem shrunk_lt (ha : 0 < a) : shrunk a < a :=
  mul_lt_of_lt_one_left ha (retain_lt e_pos e_lt)

theorem Chosen.move (ht : Chosen W P p K f) (ha : 0 < a) (ha' : a < p)
    (hs : S ∈ K) (hh : Decreases W h) :
    ((1:ℝ)/16)^(4*S.card) * ex W a (red W p a f) h ≤
      ex W (shrunk a) (red W p (shrunk a) (fun X => f (S ∪ X))) h := by
  have hp := ht.prob.pos
  have hb := ha'.trans ht.prob.small
  have he := ht.shift hs (hh.avg (div_pos ha hp).le (div_le_one_of_le₀ ha'.le hp.le))
  simp only [avg_repeat] at he
  rw [av_red hp hb,av_red hp ((shrunk_lt ha).trans hb)]
  simpa only [shrunk,mul_div_assoc] using he

end
end Flagship.Containers.Routing.Erasure
