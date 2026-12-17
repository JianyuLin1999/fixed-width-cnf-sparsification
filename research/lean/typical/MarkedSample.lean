import ExchangeLaws
import VertexSamples

/-!
# A single short-sample criterion for all families of marks
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
open Extensions
variable {a d : ℝ}

def short (h : ℕ) (X : Point n) := X.powerset.filter fun Y => Y.card < h

theorem mem_short : Y ∈ short h X ↔ Y ⊆ X ∧ Y.card < h := by simp [short]

theorem short_mono (hs : C ⊆ X) : short h C ⊆ short h X :=
  fun _ hy => mem_short.mpr ⟨(mem_short.mp hy).1.trans hs,(mem_short.mp hy).2⟩

def freq (H : Graph n 2) (F : Finset (Point n)) (Y : Point n) :=
  ((row F Y ∩ nexts H Y).card:ℝ)*2^Y.card/n

theorem freq_nn (H : Graph n 2) (F : Finset (Point n)) (Y : Point n) :
    0 ≤ freq H F Y := by unfold freq; positivity

def cost (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (X : Point n) :=
  ∑ Y ∈ short h X, freq H F Y

def hits (F : Finset (Point n)) (h : ℕ) (X : Point n) (v : Fin n) :=
  ∑ Y ∈ short h X, flag (v ∈ row F Y)

theorem hits_nn (F : Finset (Point n)) (h : ℕ) (X : Point n) (v : Fin n) :
    0 ≤ hits F h X v := sum_nonneg fun _ _ => flag_nn _

theorem hit_of_blocked {v : Fin n} (hr : Ranked h F) (hc : Free F C)
    (hv : ¬Free F (insert v C)) : 1 ≤ hits F h C v := by
  obtain ⟨Y,hy,hy',hv⟩ := blocked hr hc hv
  exact le_trans (flag_yes hv).ge
    (single_le_sum (f:=fun Y => flag (v ∈ row F Y)) (fun _ _ => flag_nn _)
      (mem_short.mpr ⟨hy,hy'⟩))

def mark (H : Graph n 2) (F : Finset (Point n)) (Y : Point n) (v : Fin n) :=
  flag (v ∈ row F Y) - freq H F Y

def test (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (g : Point n → Point n → ℝ)
    (X : Point n) (v : Fin n) := ∑ Y ∈ short h X, g X Y * mark H F Y v

def bias (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (X : Point n) (v : Fin n) :=
  hits F h X v - cost H F h X

theorem bias_eq (H : Graph n 2) (F : Finset (Point n)) (h : ℕ)
    (X : Point n) (v : Fin n) : bias H F h X v = ∑ Y ∈ short h X, mark H F Y v := by
  simp only [bias,hits,cost,mark,sum_sub_distrib]

/-- The thresholds need only hold for the short samples. Coefficients
and marks may depend on the host. -/
def Mixed (H : Graph n 2) (A : Finset (Point n)) (h t : ℕ) (d : ℝ) :=
  ∀ i ≤ t, ∀ F : Finset (Point n), ∀ g : Point n → Point n → ℝ, ∀ b : ℝ, 0 ≤ b →
    (∀ X, X.card = i → ∀ Y ∈ short h X, |g X Y| ≤ b) →
    |tip A i (test H F h g)| ≤ b*d

def Light (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ) (X : Point n) :=
  ∀ C ⊆ X, Free F C → cost H F h C ≤ a

def clean (H : Graph n 2) (F : Finset (Point n)) (h : ℕ) (a : ℝ) (C : Point n) :=
  Free F C ∧ cost H F h C ≤ a

end
end Typical.Survival
