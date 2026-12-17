import PacketLoad
import BinaryLaw

/-!
# From the finite tests to a loss of log B per deficient block
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

variable {f : Fin h → Fin m × Fin h} {i : Fin m}

variable {q : ℝ} {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)}
  {Y : Alphabet h M} {N : ℕ} {b₀ : Fin M}

open Rate
variable {G : CNF (m*h)} {z : Fin m → Fin M} {v : Fin h}
variable {B δ α x ε : ℝ} {l : ℕ}

/-- A finite test that is independent of the number of blocks. -/
structure Ready (Y : Alphabet h M) (B δ : ℝ) : Prop where
  blocks : 2 ≤ h
  alphabet : 0 < M
  bias : 1 ≤ B
  full : ∀ m, positiveInput 2 (input m Y)
  dense : ∀ {m} {V : CNF (m*h)} {W I z i},
    Scene V Y W I z → Flat I W (B/M) → i ∈ I → i ∉ deficient Y V δ

theorem concentration {s : ℕ} (ht : 0 < t) (h₁ : 16 ≤ δ*t)
    (h₂ : 2*(d:ℝ) ≤ δ*h) (hh : t*s < 4*h) :
    2*(s:ℝ) + d ≤ δ*h := by
  have hi : (t:ℝ)*s < 4*h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr ht)
  linarith only [hi,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) h),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) t)]

theorem Base.ready (hy : Base Z D e t u a) (hs : Fees K h M D.card p a R (B/M))
    (hh : 2 ≤ h) (hold : 0 < M) (hb : 1 ≤ B) (ht : 0 < t) (h₁ : 16 ≤ δ*t)
    (hr : 0 < R) (hR : t*(K*D.card)*(2*D.card) ≤ R)
    (hp : D.card*p*a*(p*(D.card*p))+1 < h)
    (h₂ : 2*((D.card*p*a*(p*(D.card*p))+1:ℕ):ℝ) ≤ δ*h) :
    Ready (letters D Z e) B δ := by
  refine ⟨hh,hold,hb,positive hy.near hp,?_⟩
  intro m V W I z i ha hf hi hw
  have h₃ := concentration ht h₁ h₂ (hy.few ha hf hs hh hi hr hR)
  let Y := letters D Z e
  let d := D.card*p*a*(p*(D.card*p))+1
  have h₄ : (h:ℝ)*h ≤ (load Y V i:ℝ) +
      h * (2*((dirty V Y I z i).card:ℝ) + (d:ℝ)) := by exact_mod_cast missing ha hi hy.near
  have h₅ := (mem_filter.mp hw).2
  nlinarith only [h₅,h₄,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) h)]

theorem Ready.retention (hd : Ready Y B δ) (hw : width 2 G) (hs : sol G ⊆ sol (input m Y)) :
    ((words Y G).card:ℝ)*B^(deficient Y G δ).card ≤ (M:ℝ)^m := by
  by_contra! h
  obtain ⟨I,U,hz,⟨z,hz'⟩,hf,⟨i,hi⟩,hl⟩ := section_exists hd.alphabet hd.bias h
  have ha : Scene G Y U I z := ⟨hw,hs,hf,hz',fun _ hh => (mem_filter.mp (hz hh)).2⟩
  exact hd.dense ha hl (mem_inter.mp hi).2 (mem_inter.mp hi).1


end
end Flagship.Folded
