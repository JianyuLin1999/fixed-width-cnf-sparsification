import PacketPrice
import EnvelopeLower

/-!
# Deterministic criteria for the full ordinary and projected lower curve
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

theorem Ready.one_piece (hd : Ready Y B δ) (hw : width 2 G) (hs : sol G ⊆ sol (input m Y)) :
    (law m Y hd.alphabet).mass (sol G) ≤ (B ^ (deficient Y G δ).card)⁻¹ := by
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hd.bias
  have hm := hd.alphabet
  rw [law,sampleLaw_mass,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hd.retention hw hs

theorem Ready.many (hd : Ready Y B δ) {G : Fin l → CNF (m*h)}
    (hw : ∀ i, width 2 (G i)) (hs : covered G ⊆ sol (input m Y))
    (hm : (l:ℝ) * Real.exp (-(x*m) * Real.log B) < (law m Y hd.alphabet).mass (covered G)) :
    ∃ i, ((deficient Y (G i) δ).card:ℝ) < x*m := by
  by_contra! hall
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hd.bias
  apply hm.not_ge
  apply (mass_union_le _ _).trans
  rw [show (l:ℝ) * Real.exp (-(x*m) * Real.log B) =
     ∑ _i : Fin l, Real.exp (-(x*m) * Real.log B) by simp]
  apply sum_le_sum
  intro i _
  refine (hd.one_piece (hw i) (fun _ hx => hs ⟨i,hx⟩)).trans ?_
  rw [neg_mul,Real.exp_neg]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_right (hall i) (Real.log_nonneg hd.bias)
  simpa only [Real.exp_nat_mul, Real.exp_log hb] using Real.exp_le_exp.mpr hh


open Binary.Paper Existential

theorem Ready.curve (hy : Ready Y B (δ^2)) (ha : 0 < α) (hu : α < 1) (hx : x ≤ 1)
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
  refine ⟨hy.full _,full_law ..,ho,?_⟩
  intro l b V hw he hm
  rw [← Tuned.expansion] at he hm
  obtain ⟨j,hj⟩ := ho (Tuned.expand b V)
    (fun j => slice_width (hw (Tuned.numbering b j).1) _) he hm
  refine ⟨(Tuned.numbering b j).1,hj.mono ?_⟩
  intro c hc
  obtain ⟨hc,hf⟩ := mem_inter.mp hc
  exact mem_inter.mpr ⟨full_width_observed (hw _) hc ((hy.full m).1 _ hf).1,hf⟩



end
end Flagship.Folded
