import VertexMask

/-!
# An approximate affine recurrence for clique survival
-/
namespace Typical.Survival
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {n j i h s u t r : ℕ} {H : Graph n 2} {F A : Finset (Point n)} {X Y C S : Point n}
variable {a b c d q x y z K L M : ℝ} {G D B : Finset (Point n)}
open Extensions Induced Signal Moments Blocks Links Packing
variable {γ β η θ ρ p R ξ δ : ℝ}
variable {Z σ : ℝ} {l m : ℕ}
variable {e : ℝ} {φ ψ : Point n → ℝ}


structure Ladder (j : ℕ) (y q e : ℝ) (p : ℕ → ℝ) : Prop where
  init : p 0 = 1
  single : y ≤ p 1 + e
  double : (y-q)*p 1 ≤ p 2 + 5*e
  step : ∀ i, i+1 < j → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    ((i:ℝ)+1)*(2*x*p (i+1) - x^2*p i) ≤
      y*p (i+1)+i*p (i+2)+((i:ℝ)+2)*e

def curve (A F : Finset (Point n)) (i : ℕ) := law A i (val F)

theorem drop_price (ha : Uniform A j) (hi : i < j) (hg : Uniform G 2) (S : Point n) :
    options A (strike S G) S i ≤ curve A (strike S G) (i+1) +
      observing A (strike S G) G 2 i := by
  rw [options,curve,observing,←tip_next ha hi,←tip_add]
  exact tip_mono ha hi fun X _ v _ => option_drop hg S X v

theorem zero_options (ha : Uniform A j) (hj : 1 < j) (hg : Uniform G 2) (S : Point n) :
    options A (strike S G) S 0 ≤ curve A (strike S G) 1 := by
  have hj' : 0 < j := by omega
  have he : observing A (strike S G) G 2 0 = 0 := by
    have h (X : Point n) (hx : X.card = 0) (v : Fin n) : hits G 2 X v = 0 := by
      apply sum_eq_zero
      intro Y hy
      apply flag_no
      intro hv
      have hY := card_le_card (mem_short.mp hy).1
      obtain ⟨hv,hw⟩ := mem_row.mp hv
      have := hg _ hw
      rw [card_insert_of_notMem hv] at this
      omega
    rw [observing]
    refine (tip_congr ha hj' (g:=fun _ _ => 0) (fun X hx v _ => by rw [h X hx,mul_zero])).trans ?_
    simp [tip,avg]
  simpa only [he,add_zero] using drop_price ha hj' hg S

theorem build_ladder (hn : 0 < n) (ha : Uniform A j) (hne : A.Nonempty) (hj : 1 < j)
    (hg : Uniform G 2) (he : 0 ≤ e)
    (ht : TraceTest A (strike S G) 2 j e) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hl : edgeRate G ≤ q*(1-vertexRate S))
    (ho : ∀ i < j, |(1-vertexRate S)*curve A (strike S G) i -
      options A (strike S G) S i| ≤ e)
    (hs : ∀ i, i+1 < j → ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      2*x*curve A (strike S G) (i+1) ≤
      twin A i (val (strike S G)) + x^2 * curve A (strike S G) i + e) :
    Ladder j (1-vertexRate S) q e (curve A (strike S G)) := by
  have hr := strike_rank hg S
  have h₀ : curve A (strike S G) 0 = 1 := (law_empty hne _).trans (flag_yes hr.empty)
  have h₁ : 1-vertexRate S ≤ curve A (strike S G) 1 + e := by
    have hw := (abs_le.mp (ho 0 (by omega))).2
    rw [h₀] at hw
    linarith only [hw,zero_options ha hj hg S]
  refine ⟨h₀,h₁,?_,?_⟩
  · have hd := (drop_price ha hj hg S).trans
      (add_le_add le_rfl (observe_pair hn ha hj hr hne ht hg))
    linarith only [hd,(abs_le.mp (ho 1 hj)).2,hl,mul_le_mul_of_nonneg_left h₁ hq,
      mul_le_of_le_one_left he hq']
  intro i hi x hx hx'
  have hb := masked_step ha hi hg S
  unfold curve at *
  linarith only [hb,mul_le_mul_of_nonneg_left (hs i hi x hx hx')
    (by positivity : 0 ≤ (i:ℝ)+1),(abs_le.mp (ho (i+1) hi)).1]

end
end Typical.Survival
