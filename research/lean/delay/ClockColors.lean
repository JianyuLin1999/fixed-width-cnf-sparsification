import ClockAverages

/-!
# Distinct thinning probabilities on two colors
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
def color (W : Finset V) (p a : V → ℝ) (φ : Finset V → Finset V → ℝ) :=
  avg W p (fun X => avg X a (φ X))

theorem avg_comm (W X : Finset V) (a b : V → ℝ) (φ : Finset V → Finset V → ℝ) :
    avg W a (fun S => avg X b (φ S)) = avg X b (fun T => avg W a (fun S => φ S T)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem color_lin (W : Finset V) (p a : V → ℝ) (x y : ℝ)
    (φ ψ : Finset V → Finset V → ℝ) :
    color W p a (fun X T => x*φ X T+y*ψ X T) =
      x*color W p a φ + y*color W p a ψ := by
  simp only [color,avg_lin]

theorem color_fixed (W : Finset V) (p : V → ℝ) (φ : Finset V → Finset V → ℝ) :
    color W p 1 φ = avg W p (fun X => φ X X) := by
  have h : ∀ (X : Finset V) (f : Finset V → ℝ), avg X 1 f = f X := by
    classical
    intro X
    induction X using Finset.induction_on with
    | empty => simp
    | insert v X hv ih => intro f; rw [avg_insert hv,ih,ih]; simp
  simp only [color,h]

theorem color_zero (W : Finset V) (p : V → ℝ) (φ : Finset V → Finset V → ℝ) :
    color W p 0 φ = avg W p (fun X => φ X ∅) := by
  have h : ∀ (X : Finset V) (f : Finset V → ℝ), avg X 0 f = f ∅ := by
    classical
    intro X
    induction X using Finset.induction_on with
    | empty => simp
    | insert v X hv ih => intro f; rw [avg_insert hv,ih]; simp
  simp only [color,h]

theorem color_insert [DecidableEq V] (hi : i ∉ W) (p a : V → ℝ)
    (φ : Finset V → Finset V → ℝ) :
    color (insert i W) p a φ = (1-p i)*color W p a φ + p i*((1-a i)*
      color W p a (fun X T => φ (insert i X) T) +
      a i*color W p a (fun X T => φ (insert i X) (insert i T))) := by
  unfold color
  rw [avg_insert hi,←avg_lin W p (1-a i) (a i)]
  congr 2
  apply avg_congr
  intro X hx
  exact avg_insert (show i ∉ X from fun h => hi (hx h)) a _

theorem combine [DecidableEq V] (hp : p = a+(1-a)*b) (hc : p*c = a*α+(1-a*α)*(b*β))
    (W : Finset V) (φ : Finset V → Finset V → ℝ) :
    color W a α (fun X S => color W b β (fun Y T => φ (X ∪ Y) (S ∪ T))) =
      color W p c φ := by
  induction W using Finset.induction_on generalizing φ with
  | empty => simp [color]
  | @insert i W hi ih =>
    simp only [color_insert hi,insert_union,union_insert,insert_idem,color_lin]
    rw [← ih,←ih (fun X S => φ (insert i X) S),←ih (fun X S => φ (insert i X) (insert i S))]
    have hp' : p i = a i + (1-a i)*b i := congrFun hp i
    have hc' : p i*c i = a i*α i + (1-a i*α i)*(b i*β i) := congrFun hc i
    exact Erasure.combine_bit hp' hc' _ _ _

theorem pair_union [DecidableEq V] (hp : p = a+(1-a)*b) (W : Finset V)
    (f : Finset V → ℝ) :
    avg W a (fun X => avg W b (fun Y => f (X ∪ Y))) = avg W p f := by
  have he := combine (α:=0) (β:=0) (c:=0) hp (by ring) W (fun X _ => f X)
  simpa only [color_zero] using he

theorem cut_union [DecidableEq V] (hp : p = a+(1-a)*b) (hc : p*c = a) (W : Finset V)
    (φ : Finset V → Finset V → ℝ) :
    avg W a (fun X => avg W b (fun Y => φ (X ∪ Y) X)) = color W p c φ := by
  have he := combine (α:=1) (β:=0) hp (by simpa using hc) W φ
  simpa only [color_zero,color_fixed,union_empty] using he

def remProb (p a : V → ℝ) := (p-a)/(1-a)

theorem rem_pos (ha : a ≺ p) (hp : p ≺ 1) : 0 ≺ remProb p a :=
  fun i => Erasure.rem_pos (ha i) (hp i)

theorem rem_lt (ha : a ≺ p) (hp : p ≺ 1) : remProb p a ≺ 1 :=
  fun i => Erasure.rem_lt (ha i) (hp i)

theorem rem_add (ha : a ≺ 1) (p : V → ℝ) : p = a+(1-a)*remProb p a :=
  funext fun i => Erasure.rem_add (ha i) (p i)

theorem mul_rate (hp : 0 ≺ p) (hb : β ≺ 1) : p*β ≺ p :=
  fun i => Erasure.mul_rate (hp i) (hb i)

variable [DecidableEq V]

def margin (W : Finset V) (b : V → ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  avg W b (fun Y => f (X ∪ Y))

def proj (W : Finset V) (p β : V → ℝ) (f : Finset V → ℝ) :=
  margin W (remProb p (p*β)) f

theorem Density.margin (hf : Density W p f) (ha : 0 ≺ a) (ha' : a ≺ 1)
    (hb : 0 ≺ b) (hb' : b ≺ 1) (hu : p = a+(1-a)*b) :
    Density W a (Vertex.margin W b f) := by
  refine ⟨ha,ha',fun X hx => avg_nn hb.le hb'.le (fun Y hy =>
    hf.nn _ (union_subset hx hy)),?_⟩
  unfold Vertex.margin
  rw [pair_union hu,hf.one]

theorem Density.proj (hf : Density W p f) (hb : 0 ≺ β) (hb' : β ≺ 1) :
    Density W (p*β) (Vertex.proj W p β f) := by
  have hh := mul_rate hf.pos hb'
  exact hf.margin (times_pos hf.pos hb) (hh.trans hf.small)
    (rem_pos hh hf.small) (rem_lt hh hf.small) (rem_add (hh.trans hf.small) p)

theorem margin_ex (hp : p = a+(1-a)*b) (hc : p*c = a) (W : Finset V)
    (f g : Finset V → ℝ) :
    ex W a (margin W b f) g = ex W p f (fun X => avg X c g) := by
  have hh := cut_union hp hc W (fun X S => f X*g S)
  simpa only [color,avg_mul,avg_scale,margin,ex] using hh

theorem proj_ex (hf : Density W p f) (hb : β ≺ 1) (g : Finset V → ℝ) :
    ex W (p*β) (proj W p β f) g = ex W p f (fun X => avg X β g) :=
  margin_ex (rem_add ((mul_rate hf.pos hb).trans hf.small) _) rfl W _ _

end
end Flagship.Containers.Routing.Vertex
