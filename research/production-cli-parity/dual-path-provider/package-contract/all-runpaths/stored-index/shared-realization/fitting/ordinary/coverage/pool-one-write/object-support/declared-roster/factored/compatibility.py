"""Compare the three product entry points against their exact prior source bodies."""
def observation(class_objects, mapped):
    def block(text, first, last):
        return text[text.index('def '+first+' '):text.index('def '+last+' ')]
    return '\n'.join([
        'import Patchelf.Elf.MappedPathSet',
        'open Patchelf Elf ClassView MappedPathSet',
        'namespace Before',
        block(class_objects, 'objectRowsAt', 'objectRows'),
        block(class_objects, 'objectLocationsAt', 'objectLocationsWith').replace('← objectRowsAt ', '← Before.objectRowsAt '),
        block(mapped, 'structuredObjects', 'runtimeObjects'),
        'end Before',
        'theorem sameRows : @ClassView.objectRowsAt = @Before.objectRowsAt := rfl',
        'theorem sameLocations : @ClassView.objectLocationsAt = @Before.objectLocationsAt := rfl',
        'theorem sameMarkers : @MappedPathSet.structuredObjects = @Before.structuredObjects := rfl',
    ])+'\n'
