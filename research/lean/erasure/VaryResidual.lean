import VaryUnion

/-!
# Densities after exposing a first sample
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

def remProb (p a : ℝ) := (p-a)/(1-a)

theorem rem_pos (ha : a < p) (hp : p < 1) : 0 < remProb p a :=
  div_pos (sub_pos.mpr ha) (sub_pos.mpr (ha.trans hp))

theorem rem_lt (ha : a < p) (hp : p < 1) : remProb p a < 1 := by
  rw [remProb,div_lt_iff₀ (sub_pos.mpr (ha.trans hp))]
  linarith

theorem rem_add (ha : a < 1) (p : ℝ) : p = a+(1-a)*remProb p a := by
  rw [remProb,mul_div_cancel₀ _ (sub_pos.mpr ha).ne']
  ring

theorem mul_rate (hp : 0 < p) (hb : β < 1) : p*β < p :=
  mul_lt_of_lt_one_right hp hb

variable [DecidableEq V]

def margin (W : Finset V) (b : ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  avg W b (fun Y => f (X ∪ Y))

def proj (W : Finset V) (p β : ℝ) (f : Finset V → ℝ) :=
  margin W (remProb p (p*β)) f

theorem Density.margin (hf : Density W p f) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) (hu : p = a+(1-a)*b) :
    Density W a (Erasure.margin W b f) := by
  refine ⟨ha,ha',fun X hx => avg_nn hb.le hb'.le (fun Y hy =>
    hf.nn _ (union_subset hx hy)),?_⟩
  unfold Erasure.margin
  rw [pair_union hu,hf.one]

theorem Density.proj (hf : Density W p f) (hb : 0 < β) (hb' : β < 1) :
    Density W (p*β) (Erasure.proj W p β f) := by
  have hh := mul_rate hf.pos hb'
  exact hf.margin (mul_pos hf.pos hb) (hh.trans hf.small)
    (rem_pos hh hf.small) (rem_lt hh hf.small) (rem_add (hh.trans hf.small) p)

theorem margin_ex (hp : p = a+(1-a)*b) (hc : p*c = a) (W : Finset V)
    (f g : Finset V → ℝ) :
    ex W a (margin W b f) g = ex W p f (fun X => avg X c g) := by
  have hh := cut_union hp hc W (fun X S => f X*g S)
  simpa only [color,avg_mul,avg_scale,margin,ex] using hh

theorem proj_ex (hf : Density W p f) (hb : β < 1) (g : Finset V → ℝ) :
    ex W (p*β) (proj W p β f) g = ex W p f (fun X => avg X β g) :=
  margin_ex (rem_add ((mul_rate hf.pos hb).trans hf.small) _) rfl W _ _

end
end Flagship.Containers.Routing.Erasure
