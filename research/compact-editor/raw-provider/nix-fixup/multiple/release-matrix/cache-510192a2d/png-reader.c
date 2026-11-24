#include "notes.h"

static int read_pixel(void *library, const char *filename) {
    void *(*create)(const char *, void *, void *, void *) = dlsym(library, "png_create_read_struct");
    void *(*info)(void *) = dlsym(library, "png_create_info_struct");
    void (*init)(void *, FILE *) = dlsym(library, "png_init_io");
    void (*read_image)(void *, void *, int, void *) = dlsym(library, "png_read_png");
    unsigned char **(*rows)(void *, void *) = dlsym(library, "png_get_rows");
    void (*destroy)(void **, void **, void **) = dlsym(library, "png_destroy_read_struct");
    if (!create || !info || !init || !read_image || !rows || !destroy) return 5;
    FILE *input = fopen(filename, "rb");
    void *png = create("1.6.43", NULL, NULL, NULL);
    if (!png || !input) return 6;
    void *metadata = info(png);
    if (!metadata) return 7;
    init(png, input);
    read_image(png, metadata, 0, NULL);
    unsigned char *pixel = rows(png, metadata)[0];
    printf("pixel %02x%02x%02x%02x\n", pixel[0], pixel[1], pixel[2], pixel[3]);
    destroy(&png, &metadata, NULL);
    fclose(input);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) return 2;
    void *library = dlopen(argv[1], RTLD_NOW);
    if (!library) { fprintf(stderr, "%s\n", dlerror()); return 3; }
    if (!dl_iterate_phdr(notes, argv[1])) return 4;
    const char *(*version)(void) = dlsym(library, "zlibVersion");
    Dl_info provider;
    if (!version || !dladdr((void *)version, &provider)) return 5;
    printf("zlib %s\nprovider %s\n", version(), provider.dli_fname);
    return argc == 3 ? read_pixel(library, argv[2]) : 0;
}
