import NineCuts

/-!
# Linear constraints evaluated on one profile
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Nine
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}


variable {f : Fin 9 → Finset V} {P Q R₀ : Finset (Fin 9)} {i₀ j₀ : Fin 9}
inductive Rule where
  | budget (k : ℕ) (S : Set9)
  | refund (k : ℕ) (i : Fin 9)
  | link (k : ℕ) (S : Set9) (i : Fin 9)

namespace Rule

def cost : Rule → ℤ
  | budget k _ => k
  | refund k _ => -(k:ℤ)
  | link .. => 0

def gain : Rule → ℕ
  | budget k S => k * level S.card
  | refund .. => 0
  | link k .. => k

def Valid (f : Fin 9 → Finset V) : Rule → Prop
  | budget _ S => S.Nonempty
  | refund .. => True
  | link _ S i => Occurs f S ∧ S.Nonempty ∧ i ∉ S

def val (R : Set9) : Rule → ℤ
  | budget k S => if Disjoint S R then k else 0
  | refund k i => if i ∉ R then -(k:ℤ) else 0
  | link k S i => if Disjoint S R ∧ i ∈ R then -(k:ℤ) else 0

theorem sound (h : System H W w T f) (a : Rule) (ha : Valid f a) :
    (∑ v ∈ active f, w v * (a.val (row f v) : ℝ)) + a.gain ≤ (a.cost : ℝ)*T := by
  cases a with
  | budget k S =>
    have h₁ := mul_le_mul_of_nonneg_left (h.bound (P:=S) ha) (Nat.cast_nonneg (α:=ℝ) k)
    simpa [val,cost,gain,mass,common,sum_filter,mul_ite,mul_add,mul_sum,mul_comm] using h₁
  | refund k i =>
    have he : (∑ v ∈ active f, if v ∈ f i then w v else 0) = T := by
      rw [←sum_filter,show (active f).filter (fun v => v ∈ f i) = f i by
        ext v; exact mem_filter.trans (and_iff_right_of_imp (@active_in V _ _ f i v)),(h.opt i).2.1]
    simp [val,gain,cost,mul_ite,←sum_mul,←he,mul_comm]
  | link k S i =>
    obtain ⟨hr,hs,hi⟩ := (show Occurs f S ∧ S.Nonempty ∧ i ∉ S from ha)
    have h₁ := mul_le_mul_of_nonneg_left (h.unit hr hs hi) (Nat.cast_nonneg (α:=ℝ) k)
    simp [val,cost,gain,mul_ite,mass,charge,common,filter_filter,sum_filter,mul_sum,mul_comm] at h₁ ⊢
    have hh (p : Prop) [Decidable p] (x : ℝ) :
        (if p then -x else 0) = -(if p then x else 0) := by split <;> simp
    simp only [hh,sum_neg_distrib]
    linarith

end Rule

end
end Flagship.Containers.Routing.Precision.Spectrum.Nine
