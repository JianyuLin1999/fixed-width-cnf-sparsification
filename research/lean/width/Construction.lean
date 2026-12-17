import Padding
import PolyQueries

/-! A hard block obtained by listing the forbidden full challenges. -/
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Construction
open Flagship.Geometry Template Challenge Rate Roots
variable {k : ℕ} {B K : Type} [Field K]

/-- A full challenge outside the retained half, in any possible layout,
contributes its positive clause to the input. -/
def core (hk : 2000 ≤ k) (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) : CNF (height k) :=
  univ.filter fun c => ∃ (o : DualBridge.Seed k) (j : Fin (slots k)) (u : Poly.Draw k B K),
    u.2 ∉ R ∧ c = positives (slot (layout hk enc o) j) (Poly.draw E u)

theorem core_shape (hk : 2000 ≤ k) (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) :
    ∀ c ∈ core hk enc E R, c.card = k ∧ ∀ l ∈ c, l.2 = true := by
  intro c hc
  obtain ⟨o,j,u,_,rfl⟩ := (mem_filter.mp hc).2
  refine ⟨(size_pos _ _).trans (Poly.full E u), ?_⟩
  intro l hl
  obtain ⟨p,_,rfl⟩ := (mem_positive _ _ _).mp hl
  rfl

theorem legal (hk : 2000 ≤ k) (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) (o' : DualBridge.Seed k) (w : Fin (slots k) → R) :
    truth (zeros (layout hk enc o') (fun v : R => Poly.graph E v) w) ∈
      sol (core hk enc E R) := by
  intro c hc
  obtain ⟨o,j,u,hu,rfl⟩ := (mem_filter.mp hc).2
  by_contra! bad
  have h : ∀ p ∈ Poly.draw E u, layout hk enc o (j,p) ∈
      zeros (layout hk enc o') (Poly.graph E) (fun i => (w i).val) := by
    intro p hp
    have hm := bad ((layout hk enc o (j,p)),true) ((mem_positive _ _ _).mpr ⟨p,hp,rfl⟩)
    exact ((false_iff _ _ true).mp hm).mpr rfl
  obtain ⟨i,hi⟩ := containment hk enc E o o' j u (fun i => (w i).val) h
  exact hu (hi.symm ▸ (w i).property)

lemma in_core (hk : 2000 ≤ k) (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) (o : DualBridge.Seed k) (j : Fin (slots k)) (u : Poly.Draw k B K)
    (hu : u.2 ∉ R) :
    positives (slot (layout hk enc o) j) (Poly.draw E u) ∈ core hk enc E R :=
  mem_filter.mpr ⟨mem_univ _,o,j,u,hu,rfl⟩

variable [Fintype K] [Fintype B]

theorem illegal (hk : 2000 ≤ k) (enc : Encoding k B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) (half : Fintype.card (Vec K k) = 2 * R.card)
    (H : CNF (height k)) (incl : core hk enc E R ⊆ H)
    (o : DualBridge.Seed k) (j : Fin (slots k)) :
    Illegal (layout hk enc o) (Poly.draw E) H j := by
  have hr : ((univ.filter fun v : Vec K k => v ∉ R).card:ℝ) =
      (Fintype.card (Vec K k):ℝ) / 2 := by
    have he : (univ.filter fun v : Vec K k => v ∉ R) = univ \ R := by ext; simp
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ,half]
    rw [show 2 * R.card - R.card = R.card by omega, Nat.cast_mul,Nat.cast_ofNat]
    ring
  unfold Illegal
  apply le_trans (b := ∑ u : Poly.Draw k B K, if u.2 ∉ R then (1:ℝ) else 0)
  · rw [Fintype.sum_prod_type]
    simp_rw [sum_boole,hr]
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Nat.cast_mul]
    exact le_of_eq (by ring)
  · apply sum_le_sum
    intro u _
    split
    · rename_i hu
      have hp : positives (slot (layout hk enc o) j) (Poly.draw E u) ∈ H :=
        incl (in_core hk enc E R o j u hu)
      simp [ind,hp]
    · exact nonneg _

theorem block_of_grid {n : ℕ} [Nonempty B] (hk : 2000 ≤ n+1)
    (hB : Fintype.card B = 2^(n+1)) (hK : Fintype.card K = 2^(2*(n+1)))
    (E : Fin (n+1) × B ↪ K) (R : Finset (Vec K (n+1)))
    (half : Fintype.card (Vec K (n+1)) = 2 * R.card) :
    Nonempty (Block (n+1)) := by
  have hv : 0 < Fintype.card (Vec K (n+1)) := Fintype.card_pos
  let : Nonempty ↥R := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
  let enc := encoding hB hK
  obtain ⟨v,anchor⟩ := exists_anchor hk enc
  obtain ⟨H,incl,shape,safe⟩ := Padding.complete hk (core hk enc E R) v (core_shape hk enc E R)
  refine ⟨{
    Seed := DualBridge.Seed (n+1)
    Point := Poly.Point (n+1) B K
    Letter := ↥R
    Draw := Poly.Draw (n+1) B K
    Aux := Poly.Seed n B
    T := univ
    ht := DualBridge.seed_nonempty _
    H := H
    input := shape
    E := layout hk enc
    Z := fun a => Poly.graph E a.val
    draw := Poly.draw E
    sample := fun a => Poly.read E a.val
    geom := Poly.sampler E R half hB hK
    legal := ?_
    illegal := fun o _ j => illegal hk enc E R half H incl o j
    specified := Flagship.Geometry.specified hk enc E hB hK
  }⟩
  intro o _ w
  apply safe _ (legal hk enc E R o w)
  have hv' : v ∉ zeros (layout hk enc o) (fun a : R => Poly.graph E a.val) w := by
    rintro ⟨j,p,_,he⟩
    exact anchor o j p he
  exact if_neg hv'

/-- Choose all field and alphabet data. Any retained half works. -/
theorem block_exists (k : ℕ) (hk : 2000 ≤ k) : Nonempty (Block k) := by
  cases k with
  | zero => omega
  | succ n =>
    let K := GaloisField 2 (2*(n+1))
    have hc : Nat.card K = 2^(2*(n+1)) := GaloisField.card _ _ (by omega)
    let : Finite K := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    let : Fintype K := Fintype.ofFinite _
    have hK : Fintype.card K = 2^(2*(n+1)) := Nat.card_eq_fintype_card.symm.trans hc
    let B := Fin (2^(n+1))
    let : Nonempty B := ⟨⟨0,by positivity⟩⟩
    have hB : Fintype.card B = 2^(n+1) := Fintype.card_fin _
    have hsize : Fintype.card (Fin (n+1) × B) ≤ Fintype.card K := by
      rw [Fintype.card_prod, Fintype.card_fin, hB, hK, two_mul, pow_add 2 (n+1) (n+1)]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=n+1)).le
    obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hsize
    have heven : Even (Fintype.card (Vec K (n+1))) := by
      unfold Vec
      rw [Fintype.card_fun, Fintype.card_fin, hK]
      exact ((even_two.pow_of_ne_zero (by omega : 2*(n+1) ≠ 0))).pow_of_ne_zero (by omega)
    obtain ⟨m,hm⟩ := heven
    obtain ⟨R,_,hr⟩ := exists_subset_card_eq
      (s := (univ : Finset (Vec K (n+1)))) (n := m) (by rw [card_univ]; omega)
    exact block_of_grid hk hB hK E R (by omega)
end Flagship.Construction
