import BistarNormal

/-!
# Cutting the sparse part while retaining a test on a neighbouring assignment
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {p : Bool}
local notation "Slice" => Parity.Region
local notation "Core" => Parity.Minimal

theorem cut_region (h : Slice S G W) (hx : Core G X) (hw : width 2 G) :
    Slice S (G \ incident G X) (W \ X) := by
  obtain ⟨i,hi⟩ := hx.element
  constructor
  · exact fun _ ha _ hc => h.legal _ ha _ (mem_sdiff.mp hc).1
  intro A ha B hb he
  exact (mem_section.mp ((h.cut hx hw hi (A i)).closed _
    (mem_section.mpr ⟨ha,rfl⟩) _ hb he)).1

theorem toggle_off (hb : B ∈ sol (G \ incident G X)) (hj : j ∈ X) :
    toggle B j ∈ sol (G \ incident G X) := by
  intro c hc
  refine preserves hb hc ?_ _
  intro hh
  obtain ⟨hg,hn⟩ := mem_sdiff.mp hc
  exact hn (incident_mem.mpr ⟨hg,_,hj,hh⟩)

theorem transfer_neighbour (h : Slice S (G \ incident G X) U) (hj : j ∈ X)
    (_ha : A ∈ S) (hb : B ∈ S) (he : ∀ i, i ∉ U → B i = A i) :
    toggle A j ∈ S → toggle B j ∈ S := by
  intro ht
  apply h.closed _ ht _ (toggle_off (h.legal _ hb) hj)
  intro i hi
  by_cases hn : i = j
  · subst i
    simp [he _ hi]
  rw [toggle_else hn,toggle_else hn,he i hi]

def base (S : Finset (Assignment n)) (i j : Fin n) (a d p : Bool) :=
  S.filter fun A => A i = a ∧ A j = d ∧ decide (toggle A j ∈ S) = p

theorem in_base : A ∈ base S i j a d p ↔
    A ∈ S ∧ A i = a ∧ A j = d ∧ decide (toggle A j ∈ S) = p := mem_filter

theorem base_fixed (S : Finset (Assignment n)) (i j : Fin n) (a d p : Bool) :
    Fixed (base S i j a d p) {i,j} := by
  intro A ha B hb r hr
  obtain ⟨_,h₁,h₂,_⟩ := in_base.mp ha
  obtain ⟨_,h₃,h₄,_⟩ := in_base.mp hb
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp_all

theorem base_region (h : Slice S (G \ incident G X) (W \ X)) (hi : i ∈ X) (hj : j ∈ X) :
    Slice (base S i j a d p) (G \ incident G X) (W \ X) := by
  constructor
  · exact fun _ ha => h.legal _ (in_base.mp ha).1
  intro A ha B hb he
  obtain ⟨ha,ha₁,ha₂,hd⟩ := in_base.mp ha
  have hbs := h.closed _ ha _ hb he
  have hh : toggle A j ∈ S ↔ toggle B j ∈ S :=
    ⟨transfer_neighbour h hj ha hbs he,transfer_neighbour h hj hbs ha
      (fun k hk => (he k hk).symm)⟩
  refine in_base.mpr ⟨hbs,(he i (by simp [hi])).trans ha₁,
    (he j (by simp [hj])).trans ha₂,?_⟩
  simpa only [←hh] using hd

end
end Flagship.Binary.Stars
