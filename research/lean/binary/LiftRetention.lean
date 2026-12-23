import LiftLoad
import BinaryLaw

/-!
# A separate price per witness bit in the retention inequality
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
variable {i j : Fin m} {v u : Fin h} {G : CNF (m*h)} {w z : Fin m → Fin M}
variable {g : (Fin m → Fin M) → Assignment b} {A : Finset (Fin b)}
variable {V : Existential.Piece (m*h) b}

structure Prices (Y : Alphabet h M) (B D δ : ℝ) : Prop where
  blocks : 2 ≤ h
  alphabet : 0 < M
  bias : 1 ≤ B
  bit : 1 ≤ D
  positive : ∀ m, positiveInput 2 (input m Y)
  data : ∃ (N a T t d : ℕ) (ρ : ℝ), Regular Y N a ρ ∧
    (∀ v, (closeSet Y v).card ≤ d) ∧
    (∀ {m : ℕ} {W : Finset (Fin m → Fin M)} {I : Finset (Fin m)} {i : Fin m},
      Flat I W (B/M) → W.Nonempty → i ∈ I →
      ((impliesZero Y I W i).card:ℝ) < (2*T+1)*(ρ*h)) ∧
    0 < ρ*h ∧ 2*h ≤ D^t ∧ B/M*(4*h:ℝ) < 1/2 ∧
    1 < (1-B/M*(4*h:ℝ))*D ∧
    2*((2*(T:ℝ)+2)*(ρ*h)) + d + t*(ρ*h) ≤ δ*h

theorem Family.dense (hf : Family Y V W g I A (B/M) D)
    (hd : Prices Y B D δ) (hi : i ∈ I) :
    i ∉ deficient Y (Existential.observed V) δ := by
  obtain ⟨N,a,T,t,d,ρ,hy,hnear,hfew,hp,ht,hq,hb,hsize⟩ := hd.data
  have hnn := div_nonneg (zero_le_one.trans hd.bias) (Nat.cast_nonneg M)
  have hh : 0 < h := lt_of_lt_of_le (by decide : 0 < 2) hd.blocks
  have hE : ((exceptions Y I W i).card:ℝ) ≤ (2*(T:ℝ)+2)*(ρ*h) := by
    have h₁ := hfew hf.flat hf.nonempty hi
    have h₂ := few_cold hf.flat hf.nonempty hi hy hnn hh hq
    refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
    rw [Nat.cast_add]
    linarith only [h₁,h₂]
  let R := ((exceptions Y I W i).card:ℝ) + (d:ℝ) + t*(ρ*h)
  have hR : 0 ≤ R := by unfold R; positivity
  have hload : (h:ℝ)^2 ≤ load Y (Existential.observed V) i +
      h*(((exceptions Y I W i).card:ℝ) + R) := by
    apply total hR
    intro v hv
    have ho := few_opponents hf.flat hf.nonempty hi hy hnn hp hf.loose hd.bit ht hb
      (v := v) (fun h => hv (mem_union_left _ h))
    have hv' := (Nat.cast_le (α := ℝ)).mpr (hf.point_degree hnear hv)
    push_cast at hv'
    unfold R
    linarith only [hv',ho]
  have hu : ((exceptions Y I W i).card:ℝ) + R ≤ δ*h := by
    unfold R
    linarith only [hE,hsize]
  intro hl
  linarith only [hload,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg h),(mem_filter.mp hl).2]

theorem Prices.retention (hd : Prices Y B D δ) (hw : Projected.Width V 2)
    (hs : Projected.Proj V ⊆ sol (input m Y)) :
    ((univ.filter (fun w => sample Y w ∈ Projected.Proj V)).card:ℝ) *
      B^(deficient Y (Existential.observed V) δ).card ≤ (M:ℝ)^m * D^b := by
  have hh : ∀ w : Fin m → Fin M, ∃ y : Assignment b, sample Y w ∈ Projected.Proj V →
      Projected.Sat V (Sum.elim (sample Y w) y) := by
    intro w
    by_cases h : sample Y w ∈ Projected.Proj V
    · obtain ⟨y,hy⟩ := h
      exact ⟨y,fun _ => hy⟩
    exact ⟨fun _ => false,fun h' => (h h').elim⟩
  choose g hg using hh
  by_contra! h
  obtain ⟨I,A,Z,hz,hn,hf,hp,⟨i,hi⟩,hl,hr⟩ := restore g hd.alphabet hd.bias hd.bit h
  have hF : Family Y V Z g I A (B/M) D :=
    ⟨hw,hs,hn,fun w hh => hg w (mem_filter.mp (hz hh)).2,hf,hp,hl,hr⟩
  exact hF.dense hd (mem_inter.mp hi).2 (mem_inter.mp hi).1

theorem Prices.one (hd : Prices Y B D δ) (hw : Projected.Width V 2)
    (hs : Projected.Proj V ⊆ sol (input m Y)) :
    (law m Y hd.alphabet).mass (Projected.Proj V) ≤
      D^b / B^(deficient Y (Existential.observed V) δ).card := by
  have hb : 0 < B := zero_lt_one.trans_le hd.bias
  have hm := hd.alphabet
  rw [law,sampleLaw_mass,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (D^b)]
  exact hd.retention hw hs

end
end Flagship.Binary.Lift
