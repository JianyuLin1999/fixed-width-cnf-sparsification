import BarrierPack

/-!
# A family of fresh witnesses on an unbounded ground set
-/
namespace Flagship.Containers.Routing.RatioBound.Barrier
open Finset Function Fragments Sprinkle Expansion
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B L K : Graph V} {W X Y S E F U T P I C D : Finset V}
variable {q p x y t a δ b u c z M R d₀ w : ℝ} {m k n r i h s l j d : ℕ} {v : V}
variable {i₀ j₀ e₀ : ℕ} {f g h₀ : Finset V → ℝ} {x₀ y₀ A₀ B₀ D₀ L₀ v₀ : ℝ}

theorem Scale.witness (g : Scale W D k s p t a z)
    (hD : 16*D.card ≤ W.card) (hz : 4 ≤ z) (hw : 16*k ≤ q*W.card)
    (hq : 0 < q) (ha : q ≤ a) (hb : 0 < b) (hc : a ≤ b*q) (hf : R ≤ (z^2/(2*b))^k) :
    Witness (family W D k s) (W ∪ D) k s W.card a t p q R (inverse k s z)⁻¹ := by
  have he := card_union_of_disjoint g.sep
  refine ⟨by omega,by omega,rank g.step _ _,?_,g.easy hz,?_,g.rare hq hb hc hf⟩
  · intro G hg
    have hu : q ≤ 1 := by linarith [g.slack,g.unit]
    apply le_trans _ (lower_bill hq.le hu g.step W D G hg)
    rw [he,Nat.cast_add]
    have hd : (16:ℝ)*D.card ≤ W.card := by exact_mod_cast hD
    linarith [mul_le_mul_of_nonneg_left hd hq.le]
  · exact div_pos (total_pos g.toParams g.ha.le) (by positivity)

structure Regime (k s n : ℕ) (a t p q b z R : ℝ) : Prop where
  step : s+2 ≤ k
  hp : 0 < p
  ht : 3*p/4 ≤ t
  top : t ≤ p
  unit : p ≤ 1
  hq : 0 < q
  ha : q ≤ a
  overhead : 4*a ≤ p
  hz : 64 ≤ z
  hn : a*n = z^2*k
  hw : 16*k ≤ q*n
  hb : 0 < b
  hc : a ≤ b*q
  hf : R ≤ (z^2/(2*b))^k

theorem Regime.fresh (g : Regime k s n a t p q b z R) (F : Finset ℕ) :
    ∃ H W, Disjoint F W ∧ Witness H W k s n a t p q R (inverse k s z)⁻¹ := by
  obtain ⟨i,hi⟩ := exists_nat_subset_range F
  let W := Ico i (i+n)
  let D := Ico (i+n) (i+n+countAux k s p z)
  have hw : W.card = n := by rw [show W = _ from rfl,Nat.card_Ico];omega
  have hd : D.card = countAux k s p z := by unfold D;rw [Nat.card_Ico];omega
  have h₁ : Disjoint W D := disjoint_left.mpr
    (fun _ hv h => (mem_Ico.mp hv).2.not_ge (mem_Ico.mp h).1)
  have h₂ : Disjoint F (W ∪ D) := by
    refine disjoint_left.mpr ?_
    intro v hv h
    have hh := mem_range.mp (hi hv)
    rcases mem_union.mp h with h|h
    · exact hh.not_ge (mem_Ico.mp h).1
    · have := (mem_Ico.mp h).1;omega
  have hz : 4 ≤ z := by linarith [g.hz]
  have ha := g.hq.trans_le g.ha
  have h := scale ⟨h₁,g.step,g.hp,g.ht,g.top,g.unit⟩ ha g.overhead hz (by rw [hw];exact g.hn) hd
  have hh : 16*D.card ≤ W.card := by
    rw [hw,hd]
    exact auxiliary_small g.hz g.unit ha g.overhead g.hn (by have := g.step;omega) s
  refine ⟨family W D k s,W ∪ D,h₂,?_⟩
  have h' := h.witness hh hz (by rw [hw];exact g.hw) g.hq g.ha g.hb g.hc g.hf
  rwa [hw] at h'

end
end Flagship.Containers.Routing.RatioBound.Barrier
