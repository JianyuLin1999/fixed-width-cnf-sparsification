import EscapeTail

/-!
# At cutoff k plus one, each original support can name just one complete core
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}


def residual (S : Finset (Finset V)) (Q : Finset V) := S.image (· \ Q)

theorem residual_size (S : Finset (Finset V)) (Q : Finset V) :
    (residual S Q).card ≤ S.card := card_image_le

theorem short_names {A : Finset I} {f : I → Finset V}
    (hf : ∀ i ∈ A, (f i).card = k) (S : Finset (Finset V)) (Q : Finset V) :
    outside A f (residual S Q) ⊆ outside A f (list S Q (k+1)) := by
  intro i hi
  obtain ⟨hi,hn⟩ := outside_mem.mp hi
  refine outside_mem.mpr ⟨hi,fun h => hn ?_⟩
  obtain ⟨U,hu,hf'⟩ := mem_biUnion.mp h
  obtain ⟨hu,hc⟩ := mem_filter.mp hu
  have h₀ : f i = U \ Q :=
    eq_of_subset_of_card_le (mem_powerset.mp hf') (by rw [hf _ hi];omega)
  exact mem_image.mpr ⟨U,hu,h₀.symm⟩

open Robust.Design
variable {l : ℕ} [Fintype I] [DecidableEq I]

theorem wire_size {x : Sample I k d g w l} (p : I × Fin w) (hp : p ∈ slots x) :
    (wire x p).card = k := by
  obtain ⟨i,j⟩ := p
  have hh := slots_mem.mp hp
  rw [wire,card_image_of_injective _ (fun a b he => congrArg Prod.snd he)]
  dsimp only
  cases he : x i with
  | inl m => exact core_size _
  | inr _ => simp [he,live] at hh

theorem small_escape {S : Finset (Finset (I × Var k d g w l))}
    {Q : Finset (I × Var k d g w l)} {x : Sample I k d g w l} (hq : Q.card < r)
    (he : escape S (present x) (slots x) (wire x) (k+1) r Q) :
    (outside (slots x) (wire x) (residual S Q)).card < 4*r :=
  (card_le_card (short_names (wire_size (x:=x)) S Q)).trans_lt
    (he.2.resolve_left (not_le.mpr hq))

end
end Robust.Explicit
