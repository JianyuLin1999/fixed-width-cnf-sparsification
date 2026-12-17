import PolyVariance
open Finset
open scoped Classical
noncomputable section
namespace Flagship.Poly
open Roots Grid Challenge
variable {n k : ℕ} {K B : Type*} [Field K]

/-- At an unobserved point at most one shift can hit, even when the point
lies in the same role as some observation. -/
lemma unique_shift (E : Fin (n+1) × B ↪ K) (o : Seed n B) (v : Vec K (n+1))
    (p : Point (n+1) B K) (hp : p ∉ read E v o) (a b : K)
    (ha : p ∈ graph E (v + shift E o a)) (hb : p ∈ graph E (v + shift E o b)) :
    a = b := by
  rcases p with ⟨i,x,y⟩
  change value _ (E (i,x)) = y at ha hb
  rw [value_add,shift,value_direction] at ha hb
  have hprod : ∏ j, (E (i,x) - col E (o.1.succAbove j) (o.2 j)) ≠ 0 := by
    intro hz
    obtain ⟨j,_,he⟩ := prod_eq_zero_iff.mp hz
    have he' : (i,x) = (o.1.succAbove j, o.2 j) := E.injective (sub_eq_zero.mp he)
    have hi := congrArg Prod.fst he'
    have hx := congrArg Prod.snd he'
    change i = _ at hi
    change x = _ at hx
    rw [hz, mul_zero, add_zero] at ha
    subst i x y
    exact hp (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  exact mul_right_cancel₀ hprod (add_left_cancel (ha.trans hb.symm))

variable [Fintype K]

omit [Field K] in
lemma at_most_one (T : K → Prop) (unique : ∀ a b, T a → T b → a = b) :
    ∑ u, ind (T u) ≤ 1 := by
  have hd : ∑ u, ind (T u) = ((univ.filter T).card:ℝ) := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro u _
    by_cases ht : T u <;> simp [ind,ht]
  rw [hd]
  have hc : (univ.filter T).card ≤ 1 := card_le_one.mpr
    fun a ha b hb => unique a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  exact_mod_cast hc

/-- Double count all translates in the full coefficient space, then discard
the excluded half. The translates do not have to preserve the retained set. -/
lemma orbit {V : Type*} [AddCommGroup V] [Fintype V]
    (R : Finset V) (half : Fintype.card V = 2 * R.card)
    (t : K → V) (F : V → ℝ) (hn : ∀ v, 0 ≤ F v)
    (c : ℝ) (cap : ∀ v, ∑ a, F (v+t a) ≤ c) :
    ∑ v : R, F v ≤ (2 / (Fintype.card K:ℝ)) * c * Fintype.card R := by
  have h := sum_le_sum (s := univ) fun v _ => cap v
  rw [sum_comm] at h
  have he (u : K) : ∑ v, F (v + t u) = ∑ v, F v := Equiv.sum_comp (Equiv.addRight (t u)) F
  simp_rw [he] at h
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, card_univ,
      half, Nat.cast_mul, Nat.cast_ofNat] at h
  have hK : (0:ℝ) < Fintype.card K := by positivity
  have hsum : (∑ v : R, F v) = ∑ v ∈ R, F v := sum_attach R F
  rw [hsum, Fintype.card_coe]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun a _ _ => hn a)).trans
  apply le_of_mul_le_mul_left _ hK
  exact h.trans (le_of_eq (by field_simp))

theorem query_bound (E : Fin (n+1) × B ↪ K) (o : Seed n B)
    (M : Finset (Point (n+1) B K) → Finset (Point (n+1) B K))
    (len : ∀ Y, (M Y).card ≤ n+1) (disj : ∀ Y, Disjoint (M Y) Y)
    (R : Finset (Vec K (n+1))) (half : Fintype.card (Vec K (n+1)) = 2 * R.card) :
    ∑ v : R, localHit (graph E) (M (read E v o)) v ≤
      2 / (Fintype.card K:ℝ) * ((n+1:ℕ):ℝ) * Fintype.card R := by
  apply orbit R half (shift E o) (fun v => localHit (graph E) (M (read E v o)) v)
    (fun _ => nonneg _)
  intro v
  simp_rw [unchanged_read]
  let L := M (read E v o)
  apply le_trans (b := ∑ a : K, ∑ p ∈ L, point (graph E) p (v + shift E o a))
  · apply sum_le_sum
    intro a _
    let w := v + shift E o a
    change localHit (graph E) L w ≤ ∑ p ∈ L, point (graph E) p w
    by_cases h : ∃ p ∈ L, p ∈ graph E w
    · rw [show localHit (graph E) L w = 1 by simp [localHit,ind,h]]
      obtain ⟨p,hp,he⟩ := h
      have hh := single_le_sum (f := fun p => point (graph E) p w)
        (fun _ _ => nonneg _) hp
      rwa [show point (graph E) p w = 1 by simp [point,ind,he]] at hh
    · rw [show localHit (graph E) L w = 0 by simp [localHit,ind,h]]
      exact sum_nonneg fun _ _ => nonneg _
  · rw [sum_comm]
    apply le_trans (b := ∑ _p ∈ L, (1:ℝ))
    · exact sum_le_sum fun p hp => at_most_one _ (unique_shift E o v p
        (disjoint_left.mp (disj _) hp))
    · rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast len (read E v o)

theorem point_bound (E : Fin (n+1) × B ↪ K)
    (R : Finset (Vec K (n+1))) (half : Fintype.card (Vec K (n+1)) = 2 * R.card)
    (p : Point (n+1) B K) :
    ∑ v : R, point (graph E) p v ≤ 2 / (Fintype.card K:ℝ) * Fintype.card R := by
  let t := fun u : K => vec (n+1) (Polynomial.C u)
  have eq (u z : K) : value (t u) z = u := by
    rw [show t u = vec (n+1) (Polynomial.C u) by rfl, value_vec (by simp)]
    simp
  apply le_trans (orbit R half t (point (graph E) p) (fun _ => nonneg _) 1 ?_)
  · simp
  intro v
  apply at_most_one (fun u => p ∈ graph E (v + t u))
  intro a b ha hb
  change value _ (E (p.1,p.2.1)) = p.2.2 at ha hb
  rw [value_add,eq] at ha hb
  exact add_left_cancel (ha.trans hb.symm)

variable [Fintype B] [Nonempty B]

/-- The complete local geometry required by the Boolean slot theorem. -/
theorem sampler (E : Fin (n+1) × B ↪ K)
    (R : Finset (Vec K (n+1))) (half : Fintype.card (Vec K (n+1)) = 2 * R.card)
    (hc : Fintype.card B = 2^(n+1)) (hK : Fintype.card K = 2^(2*(n+1))) :
    Sampler (n+1) (fun v : R => graph E v) (draw E) (fun v : R => read E v) := by
  have ep : price (n+1) = 2 / (Fintype.card K:ℝ) := by
    rw [price, hK, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨full E, fun a => on_graph E a, ?_, ?_, variance E R half hc⟩
  · intro p
    rw [ep]
    exact point_bound E R half p
  · intro M len disj
    unfold internalRate
    rw [ep, ← sum_div, sum_comm, div_le_iff₀ (by positivity)]
    have h := sum_le_sum (s := univ) (fun o _ => query_bound E o M len disj R half)
    rw [sum_const, nsmul_eq_mul, card_univ, mul_comm] at h
    exact h

end Flagship.Poly
