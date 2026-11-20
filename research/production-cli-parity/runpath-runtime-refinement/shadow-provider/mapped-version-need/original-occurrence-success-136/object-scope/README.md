# Scoped object observations

One fixture places a defined, four-byte dynamic object at virtual address 34212. Its current selected backing is the GNU provider-index word at file offset 21924. The target word changes from 8 to 42. The actual mapped symbol reader reports the changed object contents. The narrow symbol projector declines both this write and identity because the source has a sized object. A second fixture tests the section projection separately. It has one allocated object and its original-source qualifier declines even an empty schedule. [Mapped reader](ObjectControl.lean) · [Output](obj.log) · [Section reader](TestShadowIdentity.lean) · [Output](TestShadowIdentity.log)

The file mutations are registered as exact byte changes relative to the versioned input fixture, with input and result hashes. The supplemental replay recovers both files before testing the readers. [Inputs](patches.json) · [Replay](../adversarial.py)
