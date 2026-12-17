import BoxUniform

/-!
# A single alphabet with an exact prescribed marginal and a sharp expected price
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
open Real Color
variable [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
variable [DecidableEq U] [DecidableEq V] [Fintype X] [Fintype Y]


theorem calibrate [Nonempty U] {t z : State} {B : Book U} (P : Picture J U → Pack J U)
    (hf : ∀ x, Fits (P x) B) (hv : ∀ x, good (paint (P x)) x)
    (ha : z.a = t.a) (hp : z.p < t.p) (hw : 0 < c)
    (he : (t.p-z.p)*slice J U ≤ (prior J U t).E
      (fun x => gain (P x) x - c*(P x).card)) :
    ∃ M : Stage J U (Bool × Grid J U), M.Runs t z ((t.p-z.p)/c) ∧
      M.book.card ≤ Fintype.card U * B.card := by
  let M := balanced B P hf hv
  let G := (prior J U t).E (fun x => gain (P x) x)
  let W := (t.p-z.p)*slice J U
  have hW : 0 < W := mul_pos (sub_pos.mpr hp) slice_pos
  rw [Law.minus,Law.mul] at he
  have hn := (prior J U t).pos (f:=fun x => ((P x).card:ℝ)) (fun _ => by positivity)
  have hG : W ≤ G := he.trans (sub_le_self _ (mul_nonneg hw.le hn))
  have hG' : 0 < G := hW.trans_le hG
  have hh : 0 ≤ W/G := (div_pos hW hG').le
  have hb : W/G ≤ 1 := (div_le_one hG').mpr hG
  refine ⟨M.thin hh hb,Stage.runs _ ha ?_ ?_,scroll_le _⟩
  · intro v
    rw [Stage.thin_hit]
    apply mul_right_cancel₀ (show slice J U ≠ 0 from slice_pos.ne')
    rw [mul_assoc,show M.hit t v * slice J U = G from balanced_hit hf hv t v,
      div_mul_cancel₀ _ hG'.ne']
  rw [Stage.thin_cost,div_mul_eq_mul_div _ _ (slice J U),le_div_iff₀ hw]
  have hsmall : M.cost t * c ≤ G := by
    rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (balanced_price hf hv t) hw.le)
    exact le_of_sub_nonneg (hW.le.trans he)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsmall hh).trans_eq (div_mul_cancel₀ _ hG'.ne')

omit [DecidableEq J] in
theorem alphabet (A : Table J s b m) :
    ∃ B : Book (Site s m), B.card ≤ Fintype.card J * b ∧ ∀ i j, box A i j ∈ B := by
  let B := univ.biUnion fun j => univ.image (spoke (A j))
  refine ⟨B,?_,fun i j => mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ (mem_univ (i j))⟩⟩
  apply card_biUnion_le.trans
  trans ∑ _ : J, (univ:Finset (Fin b)).card
  · exact sum_le_sum fun _ _ => card_image_le
  simp

omit [Fintype U] in
theorem packed (S : I → Rect J U) (D : Finset I) :
    paint (D.image S) = D.biUnion fun i => cells (S i) := by
  ext
  simp [paint]

theorem one_stage {t z : State} (h : Feasible (Fintype.card J) s b m t η c)
    (ha : z.a = t.a) (hp : z.p < t.p) (hg : t.p-z.p ≤ η*c/2) :
    ∃ M : Stage J (Site s m) (Bool × Grid J (Site s m)),
      M.Runs t z ((t.p-z.p)/wage (Fintype.card J) s t η) ∧
      M.book.card ≤ s*m * (Fintype.card J * b) := by
  have hs := h.side
  have hm := h.site
  have : NeZero s := ⟨Nat.ne_zero_of_lt hs⟩
  have : NeZero m := ⟨hm.ne'⟩
  have hw : 0 < wage (Fintype.card J) s t η :=
    mul_pos (sub_pos.mpr h.slack) (pow_pos (by exact_mod_cast hs) _)
  obtain ⟨A,D,hv,hD⟩ := fixed_alphabet h
  obtain ⟨B,hB,hA⟩ := alphabet A
  let P := fun x => (D x).image (box A)
  have hf : ∀ x, Fits (P x) B := by
    intro x C hC j
    obtain ⟨i,_,rfl⟩ := mem_image.mp hC
    exact hA i j
  have he : ∀ x, good (paint (P x)) x := by
    intro x
    unfold P
    rw [packed]
    exact hv x
  have hnet : (t.p-z.p) * slice J (Site s m) ≤ (prior J (Site s m) t).E
      (fun x => gain (P x) x - wage (Fintype.card J) s t η * (P x).card) := by
    apply le_trans ((mul_le_mul_of_nonneg_right hg slice_pos.le).trans hD)
    apply Law.mono
    intro x
    unfold gain P
    rw [packed]
    exact sub_le_sub (le_refl _)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) hw.le)
  obtain ⟨M,hM,hc⟩ := calibrate P hf he ha hp hw hnet
  refine ⟨M,hM,hc.trans ?_⟩
  simpa [Site] using Nat.mul_le_mul_left (s*m) hB

end
end Typical.Boxes
