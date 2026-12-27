import Mccfr.Info
namespace Info

/-- The edges of a menu, and the same edges inside a larger type. -/
noncomputable def
  relabel
    {Edge  : Type*}
    {Other : Type*}
    (menu  : Finset Edge)
    (embed : Edge ↪ Other)
  :
    { e : Edge // e ∈ menu } ≃ { e : Other // e ∈ menu.map embed }
  :=
    Equiv.ofBijective (fun edge => ⟨embed edge.1, Finset.mem_map_of_mem embed edge.2⟩)
      ⟨fun _ _ same => Subtype.ext (embed.injective (congrArg Subtype.val same)), fun other => by
        obtain ⟨edge, inside, same⟩ := Finset.mem_map.mp other.2
        exact ⟨⟨edge, inside⟩, Subtype.ext same⟩⟩

end Info
