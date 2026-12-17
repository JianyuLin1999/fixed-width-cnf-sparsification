import ReusePairs
import ReuseSwitch

/-!
# Independent functions and the two bounds carried up the formula
-/
namespace Flagship.Containers.Routing.Reused
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}

def On (U : Finset V) (f : Finset V → ℝ) :=
  ∀ v ∉ U, ∀ X, f (insert v X) = f X

variable {f g : Finset V → ℝ}

theorem On.add (hf : On U f) (hg : On T g) : On (U ∪ T) (fun X => f X + g X) := by
  intro v hv X
  simp only [mem_union,not_or] at hv
  simp only [hf v hv.1,hg v hv.2]

theorem On.mul (hf : On U f) (hg : On T g) : On (U ∪ T) (fun X => f X * g X) := by
  intro v hv X
  simp only [mem_union,not_or] at hv
  simp only [hf v hv.1,hg v hv.2]

theorem On.ins (hf : On U f) (v : V) : On U (fun X => f (insert v X)) := by
  intro w hw X
  dsimp only
  rw [insert_comm,hf w hw]

theorem on_product (hd : Disjoint U T) (hu : On U f) (ht : On T g)
    (W : Finset V) (a : ℝ) :
    law W a (fun X => f X*g X) = law W a f * law W a g := by
  induction W using Finset.induction_on generalizing f g with
  | empty => simp [law,op]
  | @insert v W hv ih =>
    rw [law_insert hv,law_insert hv,law_insert hv,ih hu ht,ih (hu.ins v) (ht.ins v)]
    by_cases hh : v ∈ U
    · have he : (fun X => g (insert v X)) = g := funext (ht v (disjoint_left.mp hd hh))
      rw [he]
      ring
    have he : (fun X => f (insert v X)) = f := funext (hu v hh)
    rw [he]
    ring

theorem isolate (hd : Disjoint U T) (hf : On U f) (hq : Off T Q)
    (W : Finset V) (a c : ℝ) :
    law W a (fun X => if Q X then c else f X) =
      (1-accept W a Q)*law W a f + accept W a Q*c := by
  have h₁ : On T (testFn fun X => ¬Q X) := by
    intro v hv X
    by_cases hx : Q X <;> simp [testFn,hq v hv,hx]
  have he : (fun X => if Q X then c else f X) =
      (fun X => testFn (fun Y => ¬Q Y) X * f X + c * testFn Q X) := by
    ext X
    by_cases hh : Q X <;> simp [testFn,hh]
  rw [he,law_plus,on_product hd.symm h₁ hf]
  change accept _ _ (fun X => ¬Q X) * _ + c*accept _ _ Q = _
  rw [accept_neg]
  ring

def Lists (P : Finset V → Prop) (U W : Finset V) (q b t c : ℝ) : Prop :=
  ∃ f, On U f ∧ (∀ X ⊆ W, Menu P U W X q b t (f X)) ∧ law W (4*b*q*t) f ≤ c

def Record (P : Finset V → Prop) (U W : Finset V) (q b t : ℝ) (k : ℕ) (x : ℝ) : Prop :=
  0 ≤ x ∧
  (∃ G, Based G U ∧ (∀ X ⊆ W, Legal G X → P X) ∧ bill (4*b*q) G ≤ x) ∧
  accept W (4*b*q*t) P ≤ Real.exp (-(rateCurve k t * x)) ∧
  Lists P U W q b t (Real.exp (-(slope t k*x)))

theorem Lists.mono (h : Lists P U W q b t c) (hd : c ≤ d) :
    Lists P U W q b t d := by
  obtain ⟨f,hf,hf',hh⟩ := h
  exact ⟨f,hf,hf',hh.trans hd⟩

theorem Record.simple (h : Record P U W q b t k x)
    (hs : Scale b t k) (hk : 0 < k) :
    accept W (4*b*q*t) P ≤ Real.exp (-(3*t/4*x)) := by
  have ht := hs.time
  have hh : 3*t/4 ≤ rateCurve k t := le_trans (by linarith [hs.depth]) (rate_lower hk ht.le)
  exact h.2.2.1.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hh h.1)))

end
end Flagship.Containers.Routing.Reused
