# glua_rowan

Lossless syntax trees for GLuaLS, with the API of
[rowan](https://github.com/rust-analyzer/rowan) for immutable trees.

A tree is one flat array of its nodes and tokens in preorder, so walking it
allocates nothing and dropping it frees one block.

## License

Distributed, like rowan, under the terms of both the MIT license and the Apache
License (Version 2.0). See LICENSE-APACHE and LICENSE-MIT for details.
