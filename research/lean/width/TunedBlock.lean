import TunedPath
import Padding

/-!
# A hard family for the entire range of admissible label dimensions
-/
namespace Flagship.Tuned
open Finset Filter Rate
open scoped Classical Topology
noncomputable section
variable {d k n m : ℕ}

open Template Challenge Roots
variable {B K : Type} [Field K]

theorem complete (hk : 2 ≤ k) (H : CNF (height k d)) (v : Fin (height k d))
    (h : ∀ c ∈ H, c.card = k ∧ ∀ l ∈ c, l.2 = true) :
    ∃ H' : CNF (height k d), H ⊆ H' ∧ positiveInput k H' ∧
      (∀ b ∈ sol H, b v = true → b ∈ sol H') := by
  have hn : k ≤ height k d := Nat.le_mul_of_pos_right k (by positivity)
  choose c hc hp hv hw using Padding.through_pair (by omega : 2 ≤ k) hn v
  refine ⟨H ∪ univ.image c, subset_union_left, ⟨?_, ?_⟩, ?_⟩
  · intro C hC
    rcases mem_union.mp hC with hC | hC
    · exact h C hC
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hC
      exact ⟨hc w,hp w⟩
  · intro w
    exact ⟨c w, mem_union_right _ (mem_image_of_mem _ (mem_univ w)), hw w⟩
  · intro b hb htrue C hC
    rcases mem_union.mp hC with hC | hC
    · exact hb C hC
    · obtain ⟨w,_,rfl⟩ := mem_image.mp hC
      exact ⟨(v,true), hv w, htrue⟩

/-- A full challenge outside the retained half, in any possible layout,
contributes its positive clause to the input. -/
def core (hk : 2 ≤ k) (enc : Encoding k d B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) : CNF (height k d) :=
  univ.filter fun c => ∃ (o : Tuned.Seed k d) (j : Fin (slots d)) (u : Poly.Draw k B K),
    u.2 ∉ R ∧ c = positives (slot (layout hk enc o) j) (Poly.draw E u)

theorem core_shape (hk : 2 ≤ k) (enc : Encoding k d B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) :
    ∀ c ∈ core hk enc E R, c.card = k ∧ ∀ l ∈ c, l.2 = true := by
  intro c hc
  obtain ⟨o,j,u,_,rfl⟩ := (mem_filter.mp hc).2
  refine ⟨(size_pos _ _).trans (Poly.full E u), ?_⟩
  intro l hl
  obtain ⟨p,_,rfl⟩ := (mem_positive _ _ _).mp hl
  rfl

theorem legal (hk : 2 ≤ k) (enc : Encoding k d B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) (o' : Tuned.Seed k d) (w : Fin (slots d) → R) :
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

lemma in_core (hk : 2 ≤ k) (enc : Encoding k d B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) (o : Tuned.Seed k d) (j : Fin (slots d)) (u : Poly.Draw k B K)
    (hu : u.2 ∉ R) :
    positives (slot (layout hk enc o) j) (Poly.draw E u) ∈ core hk enc E R :=
  mem_filter.mpr ⟨mem_univ _,o,j,u,hu,rfl⟩

variable [Fintype K] [Fintype B]

theorem illegal (hk : 2 ≤ k) (enc : Encoding k d B K) (E : Fin k × B ↪ K)
    (R : Finset (Vec K k)) (half : Fintype.card (Vec K k) = 2 * R.card)
    (H : CNF (height k d)) (incl : core hk enc E R ⊆ H)
    (o : Tuned.Seed k d) (j : Fin (slots d)) :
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

theorem block_of_grid {n : ℕ} [Nonempty B] (hk : 2 ≤ n+1)
    (hB : Fintype.card B = 2^d) (hK : Fintype.card K = 2^(2*d))
    (E : Fin (n+1) × B ↪ K) (R : Finset (Vec K (n+1)))
    (half : Fintype.card (Vec K (n+1)) = 2 * R.card) :
    Nonempty (Block (n+1) d) := by
  have hv : 0 < Fintype.card (Vec K (n+1)) := Fintype.card_pos
  let : Nonempty ↥R := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
  let enc := encoding (k:=n+1) hB hK
  obtain ⟨v,anchor⟩ := exists_anchor hk enc
  obtain ⟨H,incl,shape,safe⟩ := Tuned.complete hk (core hk enc E R) v (core_shape hk enc E R)
  refine ⟨{
    Seed := Tuned.Seed (n+1) d
    Point := Poly.Point (n+1) B K
    Letter := ↥R
    Draw := Poly.Draw (n+1) B K
    Aux := Poly.Seed n B
    T := univ
    ht := seed_nonempty _ _
    H := H
    input := shape
    E := layout hk enc
    Z := fun a => Poly.graph E a.val
    draw := Poly.draw E
    sample := fun a => Poly.read E a.val
    geom := Tuned.sampler E R half hB hK
    legal := ?_
    illegal := fun o _ j => illegal hk enc E R half H incl o j
    specified := specified_grid hk enc E hB hK
  }⟩
  intro o _ w
  apply safe _ (legal hk enc E R o w)
  have hv' : v ∉ zeros (layout hk enc o) (fun a : R => Poly.graph E a.val) w := by
    rintro ⟨j,p,_,he⟩
    exact anchor o j p he
  exact if_neg hv'

/-- Choose all field and alphabet data. Any retained half works. -/
theorem block_exists (a : Valid k d) : Nonempty (Block k d) := by
  have hk := a.hk
  have hd := a.hd
  cases k with
  | zero => omega
  | succ n =>
    let K := GaloisField 2 (2*d)
    have hc : Nat.card K = 2^(2*d) := GaloisField.card _ _ (by omega)
    let : Finite K := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
    let : Fintype K := Fintype.ofFinite _
    have hK : Fintype.card K = 2^(2*d) := Nat.card_eq_fintype_card.symm.trans hc
    let B := Fin (2^d)
    let : Nonempty B := ⟨⟨0,by positivity⟩⟩
    have hB : Fintype.card B = 2^d := Fintype.card_fin _
    have hsize : Fintype.card (Fin (n+1) × B) ≤ Fintype.card K := by
      rw [Fintype.card_prod, Fintype.card_fin, hB, hK, two_mul, pow_add 2 d d]
      exact Nat.mul_le_mul_right _ a.fit
    obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le hsize
    have heven : Even (Fintype.card (Vec K (n+1))) := by
      unfold Vec
      rw [Fintype.card_fun, Fintype.card_fin, hK]
      exact ((even_two.pow_of_ne_zero (by omega : 2*d ≠ 0))).pow_of_ne_zero (by omega)
    obtain ⟨m,hm⟩ := heven
    obtain ⟨R,_,hr⟩ := exists_subset_card_eq
      (s := (univ : Finset (Vec K (n+1)))) (n := m) (by rw [card_univ]; omega)
    exact block_of_grid hk hB hK E R (by omega)

end
end Flagship.Tuned
