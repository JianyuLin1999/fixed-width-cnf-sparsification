import BlockShape

/-!
# Sharp occurrence tails for exact, partial and projected covers
-/
namespace Flagship.Binary.Paper
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {F G : CNF n} {S U : Set (Assignment n)} {i j : Fin n} {b₁ b₂ : Bool} {c : Clause n}


variable {B : ℝ} {Y : Alphabet h M} {V : CNF (m*h)}

open Existential

structure ChallengeCurve (F : CNF n) (μ : Law n) (ε x α price : ℝ) : Prop where
  positive : positiveInput 2 F
  full : μ.mass (sol F) = 1
  ordinary : ∀ {l : ℕ} (V : Fin l → CNF n), (∀ i, width 2 (V i)) →
    covered V ⊆ sol F → (l:ℝ)*price < μ.mass (covered V) →
    ∃ i, Dominates F (V i) ε x α
  projected : ∀ {l : ℕ} {b : Fin l → ℕ} (V : ∀ i, Piece n (b i)),
    (∀ i, Projected.Width (V i) 2) → Tuned.projections b V ⊆ sol F →
    (Tuned.copiesPaid b:ℝ)*price < μ.mass (Tuned.projections b V) →
    ∃ i, Dominates F (observed (V i)) ε x α

theorem make_curve (hy : Design Y B (δ^2)) (ha : 0 < α) (hu : α < 1) (hx : x ≤ 1)
    (hd : 0 < δ) (hd' : δ < 1) (ht : δ ≤ α) (hs : (1-α)*x*scale ε ≤ (1-δ)*h)
    (m : ℕ) : ChallengeCurve (input m Y) (law m Y hy.alphabet) ε x α
      (Real.exp (-(x*m) * Real.log B)) := by
  have hh : 0 < h := by have := hy.blocks; omega
  have ho : ∀ {l : ℕ} (V : Fin l → CNF (m*h)), (∀ i, width 2 (V i)) →
      covered V ⊆ sol (input m Y) → (l:ℝ)*Real.exp (-(x*m)*Real.log B) <
      (law m Y hy.alphabet).mass (covered V) → ∃ i, Dominates (input m Y) (V i) ε x α := by
    intro l V hw he hm
    obtain ⟨i,hi⟩ := hy.many hw he hm
    exact ⟨i,strong_piece hh ha hu hx hd hd' ht hs hi⟩
  refine ⟨hy.positive _,full_law ..,ho,?_⟩
  intro l b V hw he hm
  rw [← Tuned.expansion] at he hm
  obtain ⟨j,hj⟩ := ho (Tuned.expand b V)
    (fun j => slice_width (hw (Tuned.numbering b j).1) _) he hm
  refine ⟨(Tuned.numbering b j).1,hj.mono ?_⟩
  intro c hc
  obtain ⟨hc,hf⟩ := mem_inter.mp hc
  exact mem_inter.mpr ⟨full_width_observed (hw _) hc ((hy.positive m).1 _ hf).1,hf⟩

def Lower (ε x α : ℝ) :=
  ∃ h : ℕ, 0 < h ∧ ∃ (F : ∀ m : ℕ, CNF (m*h)) (μ : ∀ m : ℕ, Law (m*h)) (p : ℕ → ℝ),
    (∀ m, 0 < p m ∧ ChallengeCurve (F m) (μ m) ε x α (p m)) ∧
    ∀ P, PolyBound P → ∀ y : ℝ, 0 < y →
      ∀ᶠ m : ℕ in atTop, P (m*h) * (2:ℝ)^(ε*(m*h:ℕ)) * p m < y

theorem envelope_lower (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Lower ε x α := by
  let δ := α/4
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := by unfold δ; linarith
  have hd2 : δ^2 < 1 := by nlinarith
  filter_upwards [calibrate hx (by positivity : 0 < δ^2) hd2,
    scale_top.eventually_gt_atTop 0] with ε he hs
  obtain ⟨h,M,Y,B,hy,hl,hg⟩ := he
  have hh : 0 < h := by have := hy.blocks; omega
  refine ⟨h,hh,fun m => input m Y,fun m => law m Y hy.alphabet,_,
    fun m => ⟨Real.exp_pos _,make_curve hy ha hu hx' hd hd' (by unfold δ; linarith) ?_ m⟩,
    fun _ hp _ hc => absorbed hp hh hg hc⟩
  have hb : 1-α ≤ (1-δ)*(1-δ^2) := by
    have h₁ : 1-α ≤ (1-δ)*(1-δ) := by unfold δ; nlinarith [sq_nonneg α]
    exact h₁.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.mpr hd'.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd'.le))
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x*scale ε)]

end
end Flagship.Binary.Paper
