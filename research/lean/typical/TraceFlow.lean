import TraceCount

/-!
# A simultaneous estimate for insertions of every uniform test family
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}


def observing (A F G : Finset (Point n)) (h i : ℕ) :=
  tip A i (fun X v => val F X * hits G h X v)

def TraceTest (A F : Finset (Point n)) (h j : ℕ) (d : ℝ) :=
  ∀ i < j, ∀ s < h, ∀ G, Uniform G (s+1) →
    observing A F G h i ≤ (2^s/(n:ℝ))*(∑ v, traces A F (residualAt G v) i) + d

theorem trace_test (hn : 0 < n) (hr : Ranked h F) (hh : 0 < h)
    (ha : Uniform A j) (ha' : 0 ≤ a) (ha'' : a ≤ 1/2)
    (hd : 0 ≤ d) (hm : Mixed H A h t d)
    (hj : t ≤ j) (ht : h*u+h ≤ t) (hu : a^u ≤ d)
    (hl : avg A (fun B => flag (¬Light H F h a B)) ≤ d) :
    TraceTest A F h j (9*bill j t^4*d) := by
  intro i hi s hs G hg
  have h₁ := (le_abs_self _).trans (cross_bias (G:=G) hn hr hh ha hi ha' ha'' hd hm hj ht hu hl)
  simp only [bias,mul_sub,tip_sub,tip_before ha hi] at h₁
  have h₂ := cost_rule (H:=H) (A:=A) (i:=i) (F:=F) hg hs
  unfold observing
  linarith

def passing (h j s : ℕ) (d : ℝ) := (j*((2:ℝ)^h+1))^s*d
def addition (h j s : ℕ) (d : ℝ) := ((2:ℝ)^h+1)*passing h j s d
def leakage (h j : ℕ) (d : ℝ) := h*addition h j h d
def tracked (A F : Finset (Point n)) (h j i : ℕ) (d : ℝ) :=
  law A i (val F) + i*leakage h j d

def traceRate (s n i : ℕ) (x y : ℝ) := factor s * (x*i/n)^s * y
def entryRate (s n i : ℕ) (x y : ℝ) := ((s:ℝ)+1) * factor (s+1) * (x*i/n)^s * y / n

def Tracked (A F : Finset (Point n)) (h j i : ℕ) (x d : ℝ) :=
  ∀ s ≤ h, ∀ G, Uniform G s →
    traces A F G i ≤ traceRate s n i x (tracked A F h j i d) * G.card + passing h j s d

theorem tracked_nn (A F : Finset (Point n)) (h j i : ℕ) (hd : 0 ≤ d) :
    0 ≤ tracked A F h j i d := by
  refine add_nonneg (avg_nn fun _ _ => avg_nn fun _ _ => flag_nn _) ?_
  unfold leakage addition passing
  positivity

theorem passing_ge (hj : 1 ≤ j) (hd : 0 ≤ d) (h s : ℕ) : d ≤ passing h j s d := by
  exact le_mul_of_one_le_left hd (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hj) (le_add_of_nonneg_left (by positivity))))

theorem addition_le (hj : 1 ≤ j) (hd : 0 ≤ d) (hs : s ≤ h) :
    addition h j s d ≤ addition h j h d := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 1 ≤ (j:ℝ)*(2^h+1) := one_le_mul_of_one_le_of_one_le hj'
    (le_add_of_nonneg_left (by positivity))
  unfold addition passing
  gcongr

end
end Typical.Survival
