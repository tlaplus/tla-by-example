package tlc2.util;

import java.io.File;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.ByteBuffer;
import java.nio.channels.SeekableByteChannel;
import java.nio.file.Files;

import static java.nio.file.StandardOpenOption.READ;
import static java.nio.file.StandardOpenOption.WRITE;

// Web Image's RandomAccessFile can only open read-only handles.
class BrowserRandomAccessFile extends RandomAccessFile {
    private final SeekableByteChannel channel;

    BrowserRandomAccessFile(File file, String mode) throws IOException {
        super(createIfWritable(file, mode), "r");
        channel = mode.equals("rw") ? Files.newByteChannel(file.toPath(), READ, WRITE)
                                    : Files.newByteChannel(file.toPath(), READ);
    }

    private static File createIfWritable(File file, String mode) throws IOException {
        switch (mode) {
            case "rw":
                if (!file.exists()) Files.createFile(file.toPath());
                break;
            case "r":
                break;
            default:
                throw new IllegalArgumentException("Invalid file mode: " + mode);
        }
        return file;
    }

    @Override public long length() throws IOException { return channel.size(); }
    @Override public long getFilePointer() throws IOException { return channel.position(); }
    @Override public void seek(long position) throws IOException { channel.position(position); }

    @Override
    public void setLength(long length) throws IOException {
        if (length <= channel.size()) {
            channel.truncate(length);
        } else {
            final long position = channel.position();
            channel.position(length - 1);
            channel.write(ByteBuffer.wrap(new byte[1]));
            channel.position(Math.min(position, length));
        }
    }

    @Override
    public int read(byte[] bytes, int offset, int length) throws IOException {
        return channel.read(ByteBuffer.wrap(bytes, offset, length));
    }

    @Override
    public void write(byte[] bytes, int offset, int length) throws IOException {
        final ByteBuffer buffer = ByteBuffer.wrap(bytes, offset, length);
        while (buffer.hasRemaining()) channel.write(buffer);
    }

    @Override public int read(byte[] bytes) throws IOException { return read(bytes, 0, bytes.length); }
    @Override public void write(byte[] bytes) throws IOException { write(bytes, 0, bytes.length); }

    @Override
    public int read() throws IOException {
        final byte[] one = new byte[1];
        return read(one) < 0 ? -1 : Byte.toUnsignedInt(one[0]);
    }

    @Override public void write(int value) throws IOException { write(new byte[]{(byte) value}); }

    @Override
    public void close() throws IOException {
        try {
            channel.close();
        } finally {
            super.close();
        }
    }
}
