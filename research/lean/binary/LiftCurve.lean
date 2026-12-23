import LiftUnion
import LiftCalibration

/-!
# The sharp observed profile with a vanishing exponent per witness bit
-/
namespace Flagship.Binary.Lift
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l t s M N K T : ℕ} {p q ε ρ δ α β x y C D R B : ℝ}
variable {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}
open Existential Paper
variable {F G : CNF n} {μ : Law n} {a₀ : Fin l → ℕ} {ζ γ : ℝ}

theorem Prices.curve (hy : Prices Y B D ((α/2)^2)) (hx : 0 < x) (hx' : x ≤ 1)
    (ha : 0 < α) (hu : α < 1) (hp : 0 < scale ε)
    (hc : D ≤ Real.exp (ε^(α/256))) (hl : x*(1-α/2)*scale ε ≤ h)
    (hg : (1+α/8)*ε*h*Real.log 2 < x*Real.log B) (m : ℕ) :
    Curve (input m Y) (law m Y hy.alphabet) ε x α (ε^(α/256)) ((1+α/8)*ε) := by
  let δ := α/2
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := by unfold δ; linarith
  have hh : 0 < h := by have := hy.blocks; omega
  refine ⟨hy.positive _,full_law ..,?_⟩
  intro l a₀ V hw hs hm
  have hnn : 0 ≤ (law m Y hy.alphabet).mass (Tuned.projections a₀ V) := by
    apply sum_nonneg
    intro j _
    split
    · exact Law.nonneg _ _
    exact le_rfl
  obtain ⟨i,hi⟩ := hy.many hc hw hs (charge hm hnn hg)
  refine ⟨i,strong_piece (δ := δ) hh ha hu hx' hd hd' (by unfold δ; linarith) ?_ hi⟩
  have hb : 1-α ≤ (1-δ)*(1-δ) := by unfold δ; nlinarith [sq_nonneg α]
  change x*(1-δ)*scale ε ≤ h at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hd'.le))
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x*scale ε)]

/-- A fixed block works for every repetition count. The paid mass permits
heterogeneous numbers of bits, arbitrary overlap and non-unique witnesses. -/
theorem weighted (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ h M : ℕ, ∃ (Y : Alphabet h M) (hp : 0 < M),
      0 < h ∧ ∀ m, Curve (input m Y) (law m Y hp) ε x α
        (ε^(α/256)) ((1+α/8)*ε) := by
  let δ := α/2
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := by unfold δ; linarith
  filter_upwards [calibrate hx hd hd',scale_top.eventually_gt_atTop 0] with ε he hp
  obtain ⟨h,M,Y,B,D,hy,hc,hl,hg⟩ := he
  have hh : 0 < h := by have := hy.blocks; omega
  rw [show δ/128 = α/256 by unfold δ; ring] at hc
  rw [show δ/4 = α/8 by unfold δ; ring] at hg
  exact ⟨h,M,Y,hy.alphabet,hh,hy.curve hx hx' ha hu hp hc hl hg⟩

theorem threshold (hx : 0 < x) (hx' : x ≤ 1) (ha : 0 < α) (hu : α < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ᶠ n : ℕ in atTop,
      ∃ F : CNF n, ∃ μ : Law n, Curve F μ ε x α (ε^(α/256)) ((1+α/8)*ε) := by
  filter_upwards [weighted hx hx' ha hu] with ε hε
  obtain ⟨h,M,Y,hp,hh,hc⟩ := hε
  exact (sizes hh).frequently (Frequently.of_forall fun m => ⟨_,_,hc m⟩)

theorem witnessed (hd : Dominates F G ε x α) (hu : α < 1) (hx' : x ≤ 1) :
    Witness F G ((1-α)*x*(1-x)*scale ε/2) ((1-α)*x*scale ε) := by
  have hh := lt_of_le_of_lt (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.le)
    (sub_nonneg.mpr hx')) (Nat.cast_nonneg _)) hd.2
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  exact ⟨hd.1,v,high_mem.mp hv⟩

end
end Flagship.Binary.Lift
