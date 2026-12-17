import PacketSystem

/-!
# Local membership uses only two sets of linear equations
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

variable {v y : Fin h} {i : Fin L} {j : ZMod p} {x : Point p K}
  {f : Fin M → Vec p d}

/-- Prescribe the symbol on the j-line through x at the indicated seed. -/
def equations (γ : ZMod p) (x : Point p K) (j : ZMod p) (i : Fin L)
    (c : Vec p d) : Prop :=
  ∀ r : Fin K, (∑ a, c a * (slot γ i r)^a.val) =
    x r.succ + (seed γ K i - x 0) * j^r.succ.val

theorem symbol_label {c : Vec p d} :
    label j x = label j (symbol γ K c i) ↔ equations γ x j i c := by
  let z := x + (seed γ K i - x 0) • direction K j
  have hz : label j z = label j x := label_translate ..
  have hz' : z 0 = symbol γ K c i 0 := by simp [z,symbol,direction]
  have hf : label j x = label j (symbol γ K c i) ↔ symbol γ K c i = z :=
    ⟨fun h => vertical (h.symm.trans hz.symm) hz'.symm,fun h => h.symm ▸ hz.symm⟩
  rw [hf]
  have he (r : Fin K) : symbol γ K c i r.succ = ∑ a, c a * (slot γ i r)^a.val := by
    simp only [symbol,Fin.cons_succ,form,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  constructor
  · exact fun h r => (he r).symm.trans (congrFun h r.succ)
  intro h
  funext r
  refine Fin.cases hz'.symm (fun a => ?_) r
  exact (he a).trans (h a)

theorem equation_test {b : Fin M} :
    v ∈ letters D (fun b => symbols γ K L (f b)) e b ↔
    ∃ j ∈ D, ∃ i : Fin L, equations γ (e v) j i (f b) := by
  rw [letter_mem]
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,hh⟩ := packet_mem.mp h
    exact ⟨j,hj,i,symbol_label.mp hh⟩
  rintro ⟨j,hj,i,hi⟩
  exact ⟨_,mem_image_of_mem _ (mem_univ i),packet_mem.mpr ⟨j,hj,symbol_label.mpr hi⟩⟩

theorem separated_test (hf : Surjective f) :
    separated (letters D (fun b => symbols γ K L (f b)) e) v y ↔
      v ≠ y ∧ ¬ ∃ j ∈ D, ∃ k ∈ D, ∃ i l : Fin L, ∃ c : Vec p d,
        equations γ (e v) j i c ∧ equations γ (e y) k l c := by
  rw [separated]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro h ⟨j,hj,k,hk,i,l,c,hi,hl⟩
    obtain ⟨b,rfl⟩ := hf c
    exact h b (equation_test.mpr ⟨j,hj,i,hi⟩) (equation_test.mpr ⟨k,hk,l,hl⟩)
  intro h b hv hy
  obtain ⟨j,hj,i,hi⟩ := equation_test.mp hv
  obtain ⟨k,hk,l,hl⟩ := equation_test.mp hy
  exact h ⟨j,hj,k,hk,i,l,_,hi,hl⟩


end
end Flagship.Folded
