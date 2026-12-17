import NetChange

/-!
# A common alphabet for nondeterministic gates, including free witnesses
-/
namespace Typical.Circuit
open Finset Filter Function Flagship.Projected
open scoped Classical Topology
noncomputable section
variable {Ω I J G H A B : Type*} {n k w m q v : ℕ} {δ ε d α : ℝ}
variable {S R T U : Set (Bit Ω)} {x y z : Bit Ω} {a : I → Bit Ω}


/-- A witness is needed only if it is read by a gate or by the output. -/
def auxRef (n : ℕ) (G : Type*) (b : A) : Port (Fin n ⊕ A) G := .inl (.inr (.inr b))

theorem auxRef_inj (n : ℕ) (G : Type*) : Injective (auxRef (A:=A) n G) := by
  intro b c h
  simpa [auxRef] using h

def support [Fintype G] (N : Net (Fin n ⊕ A) G) : Finset A :=
  (reads N).preimage (auxRef n G) (auxRef_inj n G).injOn

theorem support_bound [Fintype G] (N : Net (Fin n ⊕ A) G) :
    (support N).card ≤ 2 * Fintype.card G + 1 :=
  (card_le_card_of_injOn (auxRef n G) (fun _ h => mem_preimage.mp h)
    (auxRef_inj n G).injOn).trans (reads_card N)

theorem nameable [Fintype G] (N : Net (Fin n ⊕ A) G) (hq : Fintype.card G ≤ q) :
    ∃ f : A → Fin (2*q+1), Set.InjOn f (support N) := by
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le (α:=support N) (β:=Fin (2*q+1))
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact (support_bound N).trans (by omega))
  refine ⟨fun a => if h : a ∈ support N then j ⟨a,h⟩ else 0,?_⟩
  intro a ha b hb he
  simp only [mem_coe] at ha hb
  simp only [dif_pos ha,dif_pos hb] at he
  exact congrArg Subtype.val (j.injective he)

theorem names_agree [Fintype G] (N : Net (Fin n ⊕ A) G) {f : A → B}
    (x : Assignment (Fin n)) (y : Assignment A) (z : Assignment B)
    (h : ∀ a ∈ support N, y a = z (f a)) :
    ∀ p ∈ reads N, agrees p (Sum.map id f) (Sum.elim x y) (Sum.elim x z) := by
  rintro p hp (i|a) rfl
  · rfl
  · exact h a (mem_preimage.mpr hp)

theorem extend {F : Finset A} {f : A → B} (hf : Set.InjOn f F) (y : Assignment A) :
    ∃ z : Assignment B, ∀ a ∈ F, y a = z (f a) := by
  let z (b : B) := if h : ∃ a ∈ F, f a = b then y h.choose else false
  refine ⟨z,fun a ha => ?_⟩
  have h : ∃ b ∈ F, f b = f a := ⟨a,ha,rfl⟩
  rw [show z (f a) = y h.choose by simp [z,h]]
  exact congrArg y (hf ha h.choose_spec.1 h.choose_spec.2.symm)

def accepts (N : Net (Fin n ⊕ A) G) (x : Assignment (Fin n)) : Prop :=
  ∃ (y : Assignment A) (b : G → Bool), Runs N (Sum.elim x y) b ∧
    port (Sum.elim x y) b N.2 = true

theorem accepts_names [Fintype G] (N : Net (Fin n ⊕ A) G)
    {f : A → B} (hf : Set.InjOn f (support N)) (e : G ≃ H) (x : Assignment (Fin n)) :
    accepts (relocate (Sum.map id f) e N) x ↔ accepts N x := by
  constructor
  · rintro ⟨z,b,hr,ho⟩
    have h := relocates N e _ _ (names_agree N x (z ∘ f) z (fun _ _ => rfl)) b
    exact ⟨z ∘ f,b ∘ e,h.1.mp hr,h.2.symm.trans ho⟩
  rintro ⟨y,b,hr,ho⟩
  obtain ⟨z,hz⟩ := extend hf y
  have h := relocates N e _ _ (names_agree N x y z hz) (b ∘ e.symm)
  rw [show (b ∘ e.symm) ∘ e = b by ext g; simp] at h
  exact ⟨z,b ∘ e.symm,h.1.mpr hr,h.2.trans ho⟩

end
end Typical.Circuit
